import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import vm from "node:vm";
import { PassThrough } from "node:stream";
import { AXDiffTracker, normalizeAXLine } from "../src/diff.mjs";
import { parseCDPKeyChord, CDP_MODIFIER_BITS, hasCDPModifier } from "../src/keys.mjs";
import { extractTopLevelBindings, CUAReplRuntime } from "../src/cua-repl.mjs";
import { createFrameParser, MCPStdioServer, JSONRPC_ERRORS } from "../src/protocol.mjs";
import {
  BUILD_AX_SNAPSHOT_EXPR,
  planCodexCursorMotion,
  simulateCodexSpring,
  buildBrowserCursorOverlayExpr,
  buildPasteExpr,
  buildLocatorPipelineExpr,
  buildDomSnapshotExpr,
  parseLocatorTargetToSteps,
  buildPrepareElementExpr,
  buildResolveElementRefExpr,
  buildInitUploadStagingExpr,
  buildAppendUploadChunkExpr,
  buildCommitDataTransferUploadExpr,
  buildAnnotatePageExpr,
  buildClearAnnotationsExpr,
  buildSetAnnotationsTemporarilyHiddenExpr,
  buildGetAnnotationStateExpr,
} from "../src/browser-ax.mjs";
import { formatCdpExceptionDetails, parseFrameTargetRef } from "../src/cdp-client.mjs";
import { registerProcessErrorHandlers, createComputerUseServer } from "../src/server.mjs";
import { MacBridge, isBrowserSpawnedProcess, formatHelperExitError } from "../src/mac-bridge.mjs";
import {
  checkBrowserUrlSafety,
  checkUploadPathSafety,
  assertSafeUploadPath,
} from "../src/safety-policy.mjs";

test("AXDiffTracker: initial tree, unchanged, compact diff, >75% fallback, disableDiffing, and screenshot reset", () => {
  const tracker = new AXDiffTracker();
  const baseTree = [
    'Window #101 "Test" app="com.test"',
    '  [1] Button "Save"',
    '  [2] TextField "Name" value="Alice"',
    '  [3] CheckBox "Agree" value="0"',
    '  [4] StaticText "Status: Idle"',
    '  [5] Button "Cancel"',
  ].join("\n");

  // 1. First call returns full tree
  const r1 = tracker.format("win:101", baseTree);
  assert.equal(r1.isDiff, false);
  assert.equal(r1.text, baseTree);

  // 2. Identical tree returns compact unchanged notice
  const r2 = tracker.format("win:101", baseTree);
  assert.equal(r2.isDiff, true);
  assert.equal(r2.unchanged, true);
  assert.match(r2.text, /No accessibility tree changes/);

  // 3. Small change emits compact unified-style diff
  const updatedTree = baseTree
    .replace('value="Alice"', 'value="Bob"')
    .replace('"Status: Idle"', '"Status: Saved"');
  const r3 = tracker.format("win:101", updatedTree);
  assert.equal(r3.isDiff, true);
  assert.equal(r3.unchanged, false);
  assert.match(r3.text, /-   \[2\] TextField "Name" value="Alice"/);
  assert.match(r3.text, /\+   \[2\] TextField "Name" value="Bob"/);

  // 4. disableDiffing forces full tree output
  const r4 = tracker.format("win:101", updatedTree, { disableDiffing: true });
  assert.equal(r4.isDiff, false);
  assert.equal(r4.text, updatedTree);

  // 5. markScreenshotOnly forces next getAXState to return full tree (Codex spec)
  tracker.markScreenshotOnly("win:101");
  const r5 = tracker.format("win:101", updatedTree);
  assert.equal(r5.isDiff, false);
  assert.equal(r5.text, updatedTree);

  // 6. >75% line changes on substantial tree (>8 lines) falls back to full tree instead of noisy diff
  const completelyDifferent = [
    'Window #101 "New Screen"',
    '  [1] Link "Home"',
    '  [2] Link "Settings"',
    '  [3] Link "Logout"',
    '  [4] Heading "Dashboard"',
    '  [5] Button "Refresh"',
    '  [6] TextField "Search"',
    '  [7] CheckBox "Dark Mode"',
    '  [8] Button "Export"',
    '  [9] StaticText "Footer"',
  ].join("\n");
  const r6 = tracker.format("win:101", completelyDifferent);
  assert.equal(r6.isDiff, false);
  assert.equal(r6.text, completelyDifferent);
});

test("parseCDPKeyChord: single keys, X11/xdotool keysyms, macOS chords, numpad, function keys, and error cases", () => {
  const ret = parseCDPKeyChord("Return");
  assert.equal(ret.key, "Enter");
  assert.equal(ret.code, "Enter");
  assert.equal(ret.windowsVirtualKeyCode, 13);
  assert.equal(ret.modifiers, 0);

  const copyChord = parseCDPKeyChord("super+c");
  assert.equal(copyChord.key, "c");
  assert.equal(copyChord.code, "KeyC");
  assert.equal(copyChord.modifiers, 4); // Meta = 4
  assert.deepEqual(copyChord.commands, ["copy"]);

  const x11Chord = parseCDPKeyChord("Control_L+Shift_L+period");
  assert.equal(x11Chord.key, ">");
  assert.equal(x11Chord.code, "Period");
  assert.equal(x11Chord.modifiers, 2 | 8); // Ctrl (2) | Shift (8)

  const kp = parseCDPKeyChord("KP_5");
  assert.equal(kp.code, "Numpad5");
  assert.equal(kp.location, 3);

  const f12 = parseCDPKeyChord("F12");
  assert.equal(f12.key, "F12");
  assert.equal(f12.windowsVirtualKeyCode, 123);

  const shiftedChar = parseCDPKeyChord("@");
  assert.equal(shiftedChar.key, "@");
  assert.equal(shiftedChar.code, "Digit2");
  assert.equal(shiftedChar.modifiers, 8);

  assert.throws(() => parseCDPKeyChord(""), TypeError);
  assert.throws(() => parseCDPKeyChord(null), TypeError);
  assert.throws(() => parseCDPKeyChord("super+NonExistentKeySym"), Error);
});

test("extractTopLevelBindings: let/const/var, destructuring, functions/classes, ignoring nested blocks and strings", () => {
  const sample = `
    // let ignoredInComment = 1;
    const str = "const alsoIgnored = 2; \`\${let innerTpl = 3}\`";
    let alpha = 10, beta = { nested: true };
    const { user: { id: userId, tags: [firstTag, ...restTags] = [] }, plainProp = 42 } = payload;
    var [head, , tail] = list;
    function helperFn(a, b) {
      let localInsideFn = 99;
      return a + b + localInsideFn;
    }
    async function* streamItems() {}
    class WindowController {
      method() { const insideClass = 1; }
    }
    for (let loopIdx = 0; loopIdx < 3; loopIdx++) {
      const insideLoop = loopIdx;
    }
    if (alpha > 0) {
      let insideIf = true;
    }
  `;
  const names = extractTopLevelBindings(sample).sort();
  assert.deepEqual(
    names,
    [
      "WindowController",
      "alpha",
      "beta",
      "firstTag",
      "head",
      "helperFn",
      "plainProp",
      "restTags",
      "str",
      "streamItems",
      "tail",
      "userId",
    ].sort(),
  );
});

test("createFrameParser: handles multi-byte UTF-8 split at every single byte in both NDJSON and Content-Length modes", () => {
  const payload = {
    jsonrpc: "2.0",
    id: 7,
    method: "tools/call",
    params: { text: "Xin chào 🚀 Café — 日本語テスト" },
  };
  const json = JSON.stringify(payload);

  // 1. NDJSON 1-byte-at-a-time streaming
  const ndReceived = [];
  const p1 = createFrameParser({
    onMessage: (m, framing) => ndReceived.push({ m, framing }),
  });
  const ndBytes = Buffer.from(`${json}\n`, "utf8");
  for (let i = 0; i < ndBytes.length; i++) {
    p1.push(ndBytes.subarray(i, i + 1));
  }
  assert.equal(ndReceived.length, 1);
  assert.equal(ndReceived[0].framing, "ndjson");
  assert.deepEqual(ndReceived[0].m, payload);

  // 2. Content-Length 1-byte-at-a-time streaming with multi-byte UTF-8 body
  const clReceived = [];
  const p2 = createFrameParser({
    onMessage: (m, framing) => clReceived.push({ m, framing }),
  });
  const bodyBuf = Buffer.from(json, "utf8");
  const clFrame = Buffer.concat([
    Buffer.from(`Content-Length: ${bodyBuf.length}\r\n\r\n`, "ascii"),
    bodyBuf,
  ]);
  for (let i = 0; i < clFrame.length; i++) {
    p2.push(clFrame.subarray(i, i + 1));
  }
  assert.equal(clReceived.length, 1);
  assert.equal(clReceived[0].framing, "content-length");
  assert.deepEqual(clReceived[0].m, payload);
});

test("MCPStdioServer: protocol negotiation, error handling, unknown tools, and tool error wrapping", async () => {
  const input = new PassThrough();
  const output = new PassThrough();
  const responses = [];

  const outParser = createFrameParser({
    onMessage: (m) => responses.push(m),
  });
  output.on("data", (chunk) => outParser.push(chunk));

  const srv = new MCPStdioServer({
    name: "computer-use",
    version: "1.0.0",
    instructions: "Test instructions",
    input,
    output,
    tools: [
      {
        name: "echo_tool",
        description: "Echoes text",
        inputSchema: { type: "object", properties: { msg: { type: "string" } } },
        handler: async (args) => {
          if (args.throwErr) throw new Error("Simulated failure");
          return `Echo: ${args.msg}`;
        },
      },
    ],
  });
  srv.start();

  const send = (obj) => input.write(`${JSON.stringify(obj)}\n`);

  send({ jsonrpc: "2.0", id: 1, method: "initialize", params: { protocolVersion: "2025-03-26" } });
  send({ jsonrpc: "2.0", method: "notifications/initialized" }); // Notification -> no response
  send({ jsonrpc: "2.0", id: 2, method: "tools/list" });
  send({ jsonrpc: "2.0", id: 3, method: "tools/call", params: { name: "echo_tool", arguments: { msg: "hi" } } });
  send({ jsonrpc: "2.0", id: 4, method: "tools/call", params: { name: "echo_tool", arguments: { throwErr: true } } });
  send({ jsonrpc: "2.0", id: 5, method: "tools/call", params: { name: "missing_tool", arguments: {} } });
  send({ jsonrpc: "2.0", id: 6, method: "nonexistent/method" });
  input.write("{bad json\n");

  await new Promise((r) => setTimeout(r, 80));

  const byId = (id) => responses.find((r) => r.id === id);

  assert.equal(responses.length, 7);
  assert.equal(byId(1).result.protocolVersion, "2025-03-26");
  assert.equal(byId(1).result.serverInfo.name, "computer-use");
  assert.equal(byId(2).result.tools.length, 1);
  assert.equal(byId(3).result.content[0].text, "Echo: hi");
  assert.equal(byId(4).result.isError, true);
  assert.match(byId(4).result.content[0].text, /Simulated failure/);
  assert.equal(byId(5).error.code, JSONRPC_ERRORS.INVALID_PARAMS);
  assert.equal(byId(6).error.code, JSONRPC_ERRORS.METHOD_NOT_FOUND);
  assert.equal(byId(null).error.code, JSONRPC_ERRORS.PARSE_ERROR);

  input.end();
});

test("planCodexCursorMotion: Codex CursorMotionPath scoot (<=196px) vs curved Bezier (>196px), viewport bounds clamping, and awkward-angle arc selection", () => {
  // 1. Short move <= 196px selects Scoot mode with Codex (0.19, 0.90) spring
  const shortPlan = planCodexCursorMotion({ x: 200, y: 200 }, { x: 320, y: 270 }, { width: 1280, height: 800 });
  assert.equal(shortPlan.mode, "scoot");
  assert.ok(shortPlan.distance <= 196);
  assert.equal(shortPlan.springParams.response, 0.19);
  assert.equal(shortPlan.springParams.dampingFraction, 0.9);
  assert.ok(Math.abs(shortPlan.rotationTarget) <= 70);

  // Boundary at exact 196px stays in scoot mode; 197px switches to Bezier mode
  const exactBoundary = planCodexCursorMotion({ x: 100, y: 100 }, { x: 296, y: 100 }, { width: 1280, height: 800 });
  assert.equal(exactBoundary.mode, "scoot");
  const overBoundary = planCodexCursorMotion({ x: 100, y: 100 }, { x: 297, y: 100 }, { width: 1280, height: 800 });
  assert.equal(overBoundary.mode, "bezier");

  // 2. Long diagonal move (>196px) generates a genuinely curved Bezier trajectory (not a straight line)
  const start = { x: 90, y: 130 };
  const end = { x: 790, y: 540 };
  const bounds = { width: 1280, height: 800 };
  const longPlan = planCodexCursorMotion(start, end, bounds);
  assert.equal(longPlan.mode, "bezier");
  assert.ok(longPlan.path.segments.length === 1 || longPlan.path.segments.length === 2);
  assert.equal(longPlan.springParams.dampingFraction, 0.9);
  assert.ok(longPlan.springParams.response >= 0.12 && longPlan.springParams.response <= 2.2);

  // Check endpoints match exact start and end coordinates
  const firstSample = longPlan.samples[0];
  const lastSample = longPlan.samples[longPlan.samples.length - 1];
  assert.ok(Math.abs(firstSample.x - start.x) < 1e-6);
  assert.ok(Math.abs(firstSample.y - start.y) < 1e-6);
  assert.ok(Math.abs(lastSample.x - end.x) < 1e-6);
  assert.ok(Math.abs(lastSample.y - end.y) < 1e-6);

  // Verify non-zero arc deviation from straight chord and 20px viewport margin compliance
  const chordDx = end.x - start.x;
  const chordDy = end.y - start.y;
  const chordLen = Math.hypot(chordDx, chordDy);
  let maxPerpDeviation = 0;
  for (const s of longPlan.samples) {
    const perp = Math.abs((s.x - start.x) * chordDy - (s.y - start.y) * chordDx) / chordLen;
    if (perp > maxPerpDeviation) maxPerpDeviation = perp;
    assert.ok(s.x >= 20 && s.x <= bounds.width - 20, `Sample x=${s.x} violated 20px viewport margin`);
    assert.ok(s.y >= 20 && s.y <= bounds.height - 20, `Sample y=${s.y} violated 20px viewport margin`);
  }
  assert.ok(maxPerpDeviation > 12, `Expected curved Bezier arc deviation > 12px from straight chord, got ${maxPerpDeviation}`);

  // 3. Reverse-click-angle approach (top-right -> bottom-left against -44deg resting pointer) stays smooth and in-bounds
  const reversePlan = planCodexCursorMotion({ x: 960, y: 110 }, { x: 180, y: 660 }, bounds);
  assert.equal(reversePlan.mode, "bezier");
  for (const s of reversePlan.samples) {
    assert.ok(s.x >= 20 && s.x <= bounds.width - 20);
    assert.ok(s.y >= 20 && s.y <= bounds.height - 20);
    assert.ok(Number.isFinite(s.tangentDegrees));
  }

  // 4. Negative-origin secondary monitor bounds (e.g. macOS Retina left display x=-1440..0) & cross-display union bounds
  const negBounds = { x: -1440, y: 0, width: 1440, height: 900 };
  const negPlan = planCodexCursorMotion({ x: -1250, y: 180 }, { x: -340, y: 620 }, negBounds);
  assert.equal(negPlan.mode, "bezier");
  assert.ok(
    negPlan.path.startControl.x < -1250,
    `Negative-origin startControl.x (${negPlan.path.startControl.x}) must extend along -44deg click tangent instead of clamping to 0`,
  );
  for (const s of negPlan.samples) {
    assert.ok(
      s.x >= negBounds.x + 20 && s.x <= negBounds.x + negBounds.width - 20,
      `Negative-origin sample x=${s.x} violated [-1420, -20] margin`,
    );
    assert.ok(s.y >= 20 && s.y <= negBounds.height - 20);
  }

  // Cross-monitor glide from Display 1 (x=-500) to Display 0 (x=420) inside unioned bounds
  const crossBounds = { x: -1440, y: 0, width: 3360, height: 1080 };
  const crossPlan = planCodexCursorMotion({ x: -500, y: 260 }, { x: 420, y: 520 }, crossBounds);
  assert.equal(crossPlan.mode, "bezier");
  assert.ok(crossPlan.path.startControl.x < -500, "Cross-monitor startControl must not collapse onto start");
  for (const s of crossPlan.samples) {
    assert.ok(s.x >= crossBounds.x + 20 && s.x <= crossBounds.x + crossBounds.width - 20);
    assert.ok(s.y >= 20 && s.y <= crossBounds.height - 20);
  }
});

test("Codex 240Hz VelocityVerletSimulation: unit-range [0,1] springs converge smoothly without 5% premature snap jump", () => {
  // Visibility fade-in (0 -> 1, response=0.42, damping=0.86)
  const fadeIn = simulateCodexSpring({ from: 0, to: 1, response: 0.42, dampingFraction: 0.86, dt: 1 / 120, steps: 140 });
  assert.equal(fadeIn.final.value, 1);
  // Once past 0.90, no single 120Hz frame may jump by >= 0.02 (guards against 0.05 snap threshold regression)
  for (const frame of fadeIn.trace) {
    if (frame.prev >= 0.90) {
      assert.ok(
        frame.delta < 0.015,
        `Premature snap jump detected at step ${frame.step}: ${frame.prev} -> ${frame.value} (delta=${frame.delta})`,
      );
    }
  }

  // Visibility fade-out (1 -> 0, target === 0 edge case)
  const fadeOut = simulateCodexSpring({ from: 1, to: 0, response: 0.42, dampingFraction: 0.86, dt: 1 / 120, steps: 140 });
  assert.equal(fadeOut.final.value, 0);
  for (const frame of fadeOut.trace) {
    if (frame.prev <= 0.10) {
      assert.ok(
        frame.delta < 0.015,
        `Premature fade-out snap jump at step ${frame.step}: ${frame.prev} -> ${frame.value} (delta=${frame.delta})`,
      );
    }
  }

  // Press scale release (0.70 -> 1.0, response=0.20, damping=0.85)
  const pressRelease = simulateCodexSpring({ from: 0.7, to: 1.0, response: 0.2, dampingFraction: 0.85, dt: 1 / 120, steps: 100 });
  assert.equal(pressRelease.final.value, 1);
  for (const frame of pressRelease.trace) {
    if (frame.prev >= 0.94) {
      assert.ok(frame.delta < 0.015, `Premature press-scale snap jump: ${frame.prev} -> ${frame.value}`);
    }
  }
});

test("CDP_MODIFIER_BITS & hasCDPModifier: case-insensitive modifier matching across Alt/Control/Meta/Shift and aliases", () => {
  assert.equal(CDP_MODIFIER_BITS.alt, 1);
  assert.equal(CDP_MODIFIER_BITS.Alt, 1);
  assert.equal(CDP_MODIFIER_BITS.ctrl, 2);
  assert.equal(CDP_MODIFIER_BITS.Ctrl, 2);
  assert.equal(CDP_MODIFIER_BITS.Control, 2);
  assert.equal(CDP_MODIFIER_BITS.meta, 4);
  assert.equal(CDP_MODIFIER_BITS.Meta, 4);
  assert.equal(CDP_MODIFIER_BITS.shift, 8);
  assert.equal(CDP_MODIFIER_BITS.Shift, 8);

  // Alt (1) + Shift (8) = 9
  for (const hit of ["Alt", "alt", "ALT", "option", "opt"]) {
    assert.equal(hasCDPModifier(9, hit), true, `Expected bitmask 9 to match '${hit}'`);
  }
  for (const hit of ["Shift", "shift", "SHIFT"]) {
    assert.equal(hasCDPModifier(9, hit), true, `Expected bitmask 9 to match '${hit}'`);
  }
  for (const miss of ["Control", "Ctrl", "ctrl", "Meta", "meta", "cmd", ""]) {
    assert.equal(hasCDPModifier(9, miss), false, `Expected bitmask 9 NOT to match '${miss}'`);
  }

  // Control (2) + Meta (4) = 6
  for (const hit of ["Control", "control", "Ctrl", "ctrl", "Meta", "meta", "cmd", "command"]) {
    assert.equal(hasCDPModifier(6, hit), true, `Expected bitmask 6 to match '${hit}'`);
  }
  assert.equal(hasCDPModifier(6, "Alt"), false);
  assert.equal(hasCDPModifier(6, "Shift"), false);
});

test("AXDiffTracker: value/label edits on shifted [N] lines are never masked by index-shift normalization", () => {
  const tracker = new AXDiffTracker();
  const base = [
    'Window #10 "Form"',
    '  [1] TextField "Email" value=""',
    '  [2] Button "Submit"',
    '  [3] StaticText "Status: Idle"',
    '  [4] StaticText "Step 1"',
    '  [5] StaticText "Step 2"',
    '  [6] StaticText "Step 3"',
    '  [7] StaticText "Step 4"',
    '  [8] StaticText "Step 5"',
    '  [9] StaticText "Step 6"',
  ].join("\n");
  tracker.format("win:shift-edit", base);

  const next = [
    'Window #10 "Form"',
    '  [1] StaticText "Notice"',
    '  [2] TextField "Email" value="alice@example.test"',
    '  [3] Button "Submit"',
    '  [4] StaticText "Status: Idle"',
    '  [5] StaticText "Step 1"',
    '  [6] StaticText "Step 2"',
    '  [7] StaticText "Step 3"',
    '  [8] StaticText "Step 4"',
    '  [9] StaticText "Step 5"',
    '  [10] StaticText "Step 6"',
  ].join("\n");
  const diff = tracker.format("win:shift-edit", next);
  assert.equal(diff.isDiff, true);
  assert.match(diff.text, /\+   \[1\] StaticText "Notice"/);
  assert.match(diff.text, /-   \[1\] TextField "Email" value=""/);
  assert.match(diff.text, /\+   \[2\] TextField "Email" value="alice@example\.test"/);
  assert.doesNotMatch(diff.text, /Step 3/);
});

test("Safety policy: blocks obfuscated URLs, view-source:file, cloud metadata, and browser settings while allowing localhost; blocks sensitive upload paths & symlinks", (t) => {
  for (const blockedUrl of [
    "javascript:alert(1)",
    "java\n\tscript:alert(1)",
    "view-source:file:///etc/passwd",
    "http://169.254.169.254/latest/meta-data/",
    "http://[::ffff:169.254.169.254]/latest/meta-data/",
    "chrome://settings",
    "chrome://settings/passwords",
    "brave://extensions/",
  ]) {
    const res = checkBrowserUrlSafety(blockedUrl);
    assert.equal(res.safe, false, `Expected URL '${blockedUrl}' to be blocked`);
  }

  for (const safeUrl of [
    "http://localhost:3000/dashboard",
    "http://127.0.0.1:8080/health",
    "https://example.com/docs",
  ]) {
    const res = checkBrowserUrlSafety(safeUrl);
    assert.equal(res.safe, true, `Expected URL '${safeUrl}' to be allowed: ${res.reason || ""}`);
  }

  for (const blockedPath of [
    "~/.ssh/id_rsa",
    "/etc/passwd",
    "/private/etc/hosts",
    "~/Library/Application Support/Google/Chrome/Default/Login Data",
  ]) {
    const res = checkUploadPathSafety(blockedPath);
    assert.equal(res.safe, false, `Expected upload path '${blockedPath}' to be blocked`);
    assert.throws(() => assertSafeUploadPath(blockedPath), /Blocked unsafe upload path/);
  }

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "ag-upload-safety-"));
  t.after(() => fs.rmSync(tmpDir, { recursive: true, force: true }));
  const safeFile = path.join(tmpDir, "report.txt");
  fs.writeFileSync(safeFile, "ok\n", "utf8");
  const symlinkToSecret = path.join(tmpDir, "innocent.txt");
  fs.symlinkSync("/etc/passwd", symlinkToSecret);

  assert.equal(checkUploadPathSafety(safeFile).safe, true);
  assert.equal(assertSafeUploadPath(safeFile), fs.realpathSync(safeFile));
  assert.equal(checkUploadPathSafety(symlinkToSecret).safe, false);
});

test("buildPasteExpr format='md': converts Markdown to sanitized HTML + plain fallback via ClipboardEvent and escapes XSS", () => {
  const execCommands = [];
  const dispatchedEvents = [];
  class FakeDataTransfer {
    constructor() {
      this.data = {};
    }
    setData(type, val) {
      this.data[type] = val;
    }
    getData(type) {
      return this.data[type] || "";
    }
  }
  class FakeClipboardEvent {
    constructor(type, init = {}) {
      this.type = type;
      this.clipboardData = init.clipboardData;
      this.bubbles = Boolean(init.bubbles);
      this.cancelable = Boolean(init.cancelable);
    }
  }
  const editorEl = {
    nodeType: 1,
    tagName: "DIV",
    isConnected: true,
    isContentEditable: true,
    focus() {},
    getBoundingClientRect: () => ({ left: 20, top: 30, width: 300, height: 120 }),
    dispatchEvent(ev) {
      dispatchedEvents.push(ev);
      return true;
    },
    closest: () => null,
  };
  const doc = {
    activeElement: editorEl,
    body: editorEl,
    defaultView: null,
    execCommand(cmd, _ui, val) {
      execCommands.push({ cmd, val });
      return true;
    },
    querySelectorAll: () => [],
  };
  const win = { frameElement: null };
  doc.defaultView = win;
  editorEl.ownerDocument = doc;

  const md = [
    "# Summary",
    "",
    "- **Bold** item & `inline()`",
    "- [Docs](https://example.test/docs)",
    "- [Bad](javascript:alert(1))",
    "",
    "<script>alert('xss')</script>",
  ].join("\n");

  const res = vm.runInContext(
    buildPasteExpr(null, md, "md"),
    vm.createContext({
      document: doc,
      window: win,
      DataTransfer: FakeDataTransfer,
      ClipboardEvent: FakeClipboardEvent,
      Event: class {
        constructor(type, opts) {
          this.type = type;
          Object.assign(this, opts);
        }
      },
      CSS: { escape: (s) => String(s) },
    }),
  );

  assert.equal(res.ok, true);
  assert.equal(dispatchedEvents.length, 1);
  const dtHtml = dispatchedEvents[0].clipboardData.getData("text/html");
  const dtPlain = dispatchedEvents[0].clipboardData.getData("text/plain");
  assert.match(dtHtml, /<h1>Summary<\/h1>/);
  assert.match(dtHtml, /<ul><li><strong>Bold<\/strong> item &amp; <code>inline\(\)<\/code><\/li>/);
  assert.match(dtHtml, /<a href="https:\/\/example\.test\/docs">Docs<\/a>/);
  assert.doesNotMatch(dtHtml, /javascript:/i);
  assert.doesNotMatch(dtHtml, /<script>/i);
  assert.match(dtHtml, /&lt;script&gt;alert/);
  assert.match(dtPlain, /Bold item & inline\(\)/);
  assert.equal(execCommands[0]?.cmd, "insertHTML");
  assert.equal(execCommands[0]?.val, dtHtml);
});

test("buildLocatorPipelineExpr & buildDomSnapshotExpr: resolves nested ShadowRoot -> same-origin iframe -> ShadowRoot for getByRole, getByText, getByLabel, selectOption, and setChecked", () => {
  const makeNode = ({
    tag,
    nodeType = 1,
    id = "",
    attrs = {},
    text = "",
    value = "",
    checked = false,
    ownerDocument = null,
    options = [],
    multiple = false,
  }) => {
    const attrMap = new Map(Object.entries(attrs));
    if (id) attrMap.set("id", id);
    const node = {
      nodeType,
      tagName: String(tag || "").toUpperCase(),
      id,
      value,
      checked,
      multiple,
      options,
      isConnected: true,
      shadowRoot: null,
      contentDocument: null,
      parentElement: null,
      ownerDocument,
      children: [],
      childNodes: text ? [{ nodeType: 3, textContent: text }] : [],
      get textContent() {
        return this.childNodes.map((c) => c.textContent || "").join("") || "";
      },
      get innerText() {
        return this.textContent;
      },
      getAttribute(k) {
        return attrMap.has(k) ? attrMap.get(k) : null;
      },
      hasAttribute(k) {
        return attrMap.has(k);
      },
      closest(sel) {
        let cur = this;
        while (cur) {
          if (sel === "[data-ag-cua-ignore]" && cur.hasAttribute?.("data-ag-cua-ignore")) return cur;
          if (sel === "label" && cur.tagName === "LABEL") return cur;
          cur = cur.parentElement;
        }
        return null;
      },
      matches(sel) {
        if (sel.startsWith("#")) return this.id === sel.slice(1);
        if (sel.startsWith("[data-testid]")) return this.hasAttribute("data-testid");
        if (sel.startsWith("[placeholder]")) return this.hasAttribute("placeholder");
        return this.tagName === sel.toUpperCase();
      },
      appendChild(ch) {
        ch.parentElement = this;
        if (!ch.ownerDocument && this.ownerDocument) ch.ownerDocument = this.ownerDocument;
        this.childNodes.push(ch);
        if (ch.nodeType === 1) this.children.push(ch);
        return ch;
      },
      attachShadow() {
        const sr = {
          nodeType: 11,
          children: [],
          childNodes: [],
          ownerDocument: this.ownerDocument,
          appendChild(ch) {
            ch.parentElement = null;
            this.childNodes.push(ch);
            if (ch.nodeType === 1) this.children.push(ch);
            return ch;
          },
          querySelectorAll(sel) {
            return queryRoot(this, sel);
          },
          querySelector(sel) {
            return queryRoot(this, sel)[0] || null;
          },
        };
        this.shadowRoot = sr;
        return sr;
      },
      scrollIntoView() {},
      getBoundingClientRect: () => ({ left: 40, top: 60, width: 120, height: 32, right: 160, bottom: 92 }),
      dispatchEvent() {
        return true;
      },
      querySelector(sel) {
        return queryRoot(this, sel)[0] || null;
      },
      querySelectorAll(sel) {
        return queryRoot(this, sel);
      },
    };
    return node;
  };

  function matchesSelectorList(el, sel) {
    const parts = String(sel).split(",").map((s) => s.trim());
    return parts.some((p) => {
      if (p === "*") return true;
      if (p === "[data-testid]") return el.hasAttribute?.("data-testid");
      if (p === "[placeholder]") return el.hasAttribute?.("placeholder");
      if (p === "[role]") return el.hasAttribute?.("role");
      if (p === "[contenteditable]") return Boolean(el.isContentEditable);
      if (/^label\[for="(.+)"\]$/.test(p)) {
        const m = /^label\[for="(.+)"\]$/.exec(p);
        return el.tagName === "LABEL" && el.getAttribute?.("for") === m[1];
      }
      if (p.startsWith("#")) return el.id === p.slice(1);
      return el.tagName === p.toUpperCase();
    });
  }

  function queryRoot(root, sel) {
    const out = [];
    const walk = (container) => {
      for (const c of container.children || []) {
        if (matchesSelectorList(c, sel)) out.push(c);
        walk(c);
      }
    };
    walk(root);
    return out;
  }

  const makeDoc = (frameEl = null) => {
    const idMap = new Map();
    const doc = {
      nodeType: 9,
      children: [],
      body: null,
      defaultView: {
        frameElement: frameEl,
        getComputedStyle: () => ({ display: "block", visibility: "visible", opacity: "1" }),
      },
      getElementById: (id) => idMap.get(id) || null,
      querySelectorAll: (sel) => queryRoot(doc.body, sel),
      querySelector: (sel) => queryRoot(doc.body, sel)[0] || null,
      _register(el) {
        if (el.id) idMap.set(el.id, el);
      },
    };
    doc.body = makeNode({ tag: "BODY", ownerDocument: doc });
    doc.children.push(doc.body);
    return doc;
  };

  const topDoc = makeDoc(null);
  const outerWidget = makeNode({ tag: "DIV", attrs: { "data-testid": "outer-widget" }, ownerDocument: topDoc });
  topDoc.body.appendChild(outerWidget);
  const outerShadow = outerWidget.attachShadow();
  const nestedFrame = makeNode({ tag: "IFRAME", id: "inner-frame", ownerDocument: topDoc });
  outerShadow.appendChild(nestedFrame);

  const innerDoc = makeDoc(nestedFrame);
  nestedFrame.contentDocument = innerDoc;
  const innerCard = makeNode({ tag: "DIV", ownerDocument: innerDoc });
  innerDoc.body.appendChild(innerCard);
  const innerShadow = innerCard.attachShadow();

  const planLabel = makeNode({ tag: "LABEL", attrs: { for: "plan-select" }, text: "Subscription Plan", ownerDocument: innerDoc });
  const optBasic = { value: "basic", text: "Basic", index: 0, selected: true };
  const optPro = { value: "pro", text: "Pro Tier", index: 1, selected: false };
  const planSelect = makeNode({
    tag: "SELECT",
    id: "plan-select",
    attrs: { "data-testid": "plan-picker" },
    options: [optBasic, optPro],
    ownerDocument: innerDoc,
  });
  innerDoc._register(planSelect);
  const agreeBox = makeNode({
    tag: "INPUT",
    attrs: { type: "checkbox", "aria-label": "Accept SLA" },
    ownerDocument: innerDoc,
  });
  const saveBtn = makeNode({ tag: "BUTTON", text: "Save Tier", ownerDocument: innerDoc });
  innerShadow.appendChild(planLabel);
  innerShadow.appendChild(planSelect);
  innerShadow.appendChild(agreeBox);
  innerShadow.appendChild(saveBtn);

  const runPipe = (steps, opSpec) =>
    JSON.parse(
      JSON.stringify(
        vm.runInContext(
          buildLocatorPipelineExpr(steps, opSpec),
          vm.createContext({
            document: topDoc,
            window: topDoc.defaultView,
            CSS: { escape: (s) => String(s) },
            Event: class {
              constructor(type, opts) {
                this.type = type;
                Object.assign(this, opts);
              }
            },
          }),
        ),
      ),
    );

  // Nested ShadowRoot -> iframe -> ShadowRoot lookup via role, text, and label
  assert.equal(runPipe([{ kind: "role", role: "button", name: "Save Tier" }], { op: "count" }).count, 1);
  assert.equal(runPipe([{ kind: "text", text: "Save Tier", exact: true }], { op: "isVisible" }).visible, true);
  const selRes = runPipe(
    [{ kind: "label", text: "Subscription Plan" }],
    { op: "selectOption", values: ["pro"] },
  );
  assert.equal(selRes.ok, true);
  assert.deepEqual(selRes.selectedValues, ["pro"]);
  assert.equal(optBasic.selected, false);
  assert.equal(optPro.selected, true);
  assert.equal(planSelect.value, "pro");

  const chkRes = runPipe(
    [{ kind: "role", role: "checkbox", name: "Accept SLA" }],
    { op: "setChecked", checked: true },
  );
  assert.equal(chkRes.ok, true);
  assert.equal(chkRes.needsClick, true);

  const snap = vm.runInContext(
    buildDomSnapshotExpr({ maxDepth: 10, maxNodes: 100 }),
    vm.createContext({ document: topDoc }),
  );
  assert.equal(snap.ok, true);
  assert.match(JSON.stringify(snap.tree), /Save Tier/);
});

test("CUAReplRuntime: emits [cua_repl API quickstart] once on first surface call, exposes nodeRepl.cwd(), and aborts timed-out scripts cleanly", async () => {
  let getTabCalls = 0;
  const mockBrowserManager = {
    async getTab(id) {
      getTabCalls += 1;
      return {
        id: String(id),
        browserId: "iab",
        async getAXState() {
          return { stateText: `AX state for ${id}` };
        },
      };
    },
  };
  const repl = new CUAReplRuntime({
    macBridge: {},
    browserManager: mockBrowserManager,
    diffTracker: new AXDiffTracker(),
  });

  // 1. nodeRepl.cwd() works as a function returning process.cwd()
  const cwdOut = await repl.execute("return nodeRepl.cwd();");
  assert.equal(cwdOut[0].text, process.cwd());

  // 2. First surface call queues [cua_repl API quickstart] once; second call does not repeat it
  const firstSurface = await repl.execute(`await cua.getTab("mock-tab-1", { emit: false }); return "first-ok";`);
  assert.ok(
    firstSurface.some((c) => c.type === "text" && c.text.includes("[cua_repl API quickstart]")),
    "First surface call must emit [cua_repl API quickstart]",
  );
  const secondSurface = await repl.execute(`await cua.getTab("mock-tab-1", { emit: false }); return "second-ok";`);
  assert.equal(
    secondSurface.some((c) => c.type === "text" && c.text.includes("[cua_repl API quickstart]")),
    false,
    "Second surface call must not repeat [cua_repl API quickstart]",
  );

  // 3. Timeout aborts execution and blocks subsequent zombie surface actions in the expired async context
  const callsBeforeTimeout = getTabCalls;
  let zombieError = null;
  repl.context.__captureZombieErr = (err) => {
    zombieError = err;
  };
  await assert.rejects(
    () =>
      repl.execute(
        `
        await new Promise((r) => setTimeout(r, 45));
        try {
          await cua.getTab("mock-tab-1", { emit: false });
        } catch (err) {
          __captureZombieErr(err?.message || String(err));
        }
        `,
        15,
      ),
    /timed out after 15ms/i,
  );
  await new Promise((r) => setTimeout(r, 60));
  assert.match(String(zombieError || ""), /timed out after 15ms/i);
  assert.equal(getTabCalls, callsBeforeTimeout, "Timed-out turn must not execute post-timeout getTab()");

  // 4. Subsequent execution recovers cleanly
  const afterRecovery = await repl.execute('return "recovered";');
  assert.equal(afterRecovery[0].text, "recovered");
});

test("v7 Engine Helpers: formatCdpExceptionDetails, parseFrameTargetRef, parseLocatorTargetToSteps & registerProcessErrorHandlers", () => {
  // 1. Unmasked CDP exception formatting: never short-circuits on CDP literal "Uncaught"
  assert.equal(
    formatCdpExceptionDetails({
      text: "Uncaught",
      exception: { description: "TypeError: Cannot read properties of null (reading 'click')" },
    }),
    "TypeError: Cannot read properties of null (reading 'click')",
  );
  assert.equal(
    formatCdpExceptionDetails({ text: "Uncaught", exception: { value: "Custom thrown string" } }),
    "Custom thrown string",
  );
  assert.equal(formatCdpExceptionDetails({ text: "SyntaxError: Unexpected token" }), "SyntaxError: Unexpected token");
  assert.equal(formatCdpExceptionDetails(null, "Fallback error"), "Fallback error");

  // 2. OOPIF [fN:M] target reference parser
  assert.deepEqual(parseFrameTargetRef("[f1:12]"), { frameKey: "f1", elementIndex: 12 });
  assert.deepEqual(parseFrameTargetRef("f2:7"), { frameKey: "f2", elementIndex: 7 });
  assert.equal(parseFrameTargetRef("42"), null);
  assert.equal(parseFrameTargetRef(12), null);
  assert.equal(parseFrameTargetRef("role=button[name='Save']"), null);

  // 3. Single-source locator target parser
  assert.deepEqual(parseLocatorTargetToSteps('role=button[name="Save Draft"][exact=true]'), [
    { kind: "role", role: "button", name: "Save Draft", exact: true },
  ]);
  assert.deepEqual(parseLocatorTargetToSteps('css=#panel >> role=link[name="Details"]'), [
    { kind: "css", selector: "#panel" },
    { kind: "role", role: "link", name: "Details", exact: false },
  ]);
  assert.deepEqual(parseLocatorTargetToSteps('label="Email Address"'), [
    { kind: "label", text: "Email Address", exact: false },
  ]);

  // 4. Process error boundary writes structured JSON diagnostics to stderr & unregisters cleanly
  const errLines = [];
  const fakeStderr = { write: (s) => errLines.push(String(s)) };
  const unregister = registerProcessErrorHandlers(fakeStderr);
  try {
    const rejListeners = process.listeners("unhandledRejection");
    const uncListeners = process.listeners("uncaughtException");
    assert.ok(rejListeners.length >= 1 && uncListeners.length >= 1);
    rejListeners[rejListeners.length - 1](new Error("isolated async race"));
    assert.equal(errLines.length, 1);
    assert.match(errLines[0], /^\[computer-use-mcp\] \{/);
    const parsed = JSON.parse(errLines[0].replace(/^\[computer-use-mcp\] /, ""));
    assert.equal(parsed.kind, "unhandledRejection");
    assert.equal(parsed.message, "isolated async race");
  } finally {
    unregister();
  }
});

test("v7 Browser AX & Unified Resolver: defensive walk(), display:contents/zero-rect modals, interactive heading/textbox descendants, priority budget (dialog-first + offscreen chrome collapse), and safe 1-shot semantic rebind", () => {
  const makeEl = ({
    tag = "DIV",
    id = "",
    attrs = {},
    text = "",
    rect = { left: 20, top: 40, width: 120, height: 32 },
    style = { display: "block", visibility: "visible", opacity: "1", cursor: "default" },
    ownerDocument = null,
    isContentEditable = false,
    throwOnRect = false,
    throwOnAttr = false,
  } = {}) => {
    const attrMap = new Map(Object.entries(attrs));
    if (id) attrMap.set("id", id);
    const el = {
      nodeType: 1,
      tagName: tag.toUpperCase(),
      id,
      isConnected: true,
      isContentEditable,
      style,
      shadowRoot: null,
      contentDocument: null,
      parentElement: null,
      ownerDocument,
      children: [],
      childNodes: text ? [{ nodeType: 3, textContent: text }] : [],
      get textContent() {
        return this.childNodes.map((c) => c.textContent || "").join("");
      },
      get innerText() {
        return this.textContent;
      },
      getAttribute(k) {
        if (throwOnAttr) throw new Error("Exotic node getAttribute failed");
        return attrMap.has(k) ? attrMap.get(k) : null;
      },
      hasAttribute(k) {
        if (throwOnAttr) throw new Error("Exotic node hasAttribute failed");
        return attrMap.has(k);
      },
      closest(sel) {
        let cur = this;
        while (cur) {
          if (sel === "[data-ag-cua-ignore]" && cur.hasAttribute?.("data-ag-cua-ignore")) return cur;
          if (sel === "label" && cur.tagName === "LABEL") return cur;
          cur = cur.parentElement;
        }
        return null;
      },
      matches(sel) {
        if (sel.startsWith("#")) return this.id === sel.slice(1);
        if (sel === "[data-testid]") return this.hasAttribute("data-testid");
        if (sel === "[role]") return this.hasAttribute("role");
        return this.tagName === sel.toUpperCase();
      },
      appendChild(ch) {
        ch.parentElement = this;
        if (!ch.ownerDocument && this.ownerDocument) ch.ownerDocument = this.ownerDocument;
        this.childNodes.push(ch);
        if (ch.nodeType === 1) this.children.push(ch);
        return ch;
      },
      removeChild(ch) {
        this.children = this.children.filter((x) => x !== ch);
        this.childNodes = this.childNodes.filter((x) => x !== ch);
        ch.parentElement = null;
        ch.isConnected = false;
      },
      attachShadow() {
        const sr = {
          nodeType: 11,
          children: [],
          childNodes: [],
          ownerDocument: this.ownerDocument,
          appendChild(ch) {
            ch.parentElement = null;
            this.childNodes.push(ch);
            if (ch.nodeType === 1) this.children.push(ch);
            return ch;
          },
          querySelectorAll: (s) => queryTree(sr, s),
          querySelector: (s) => queryTree(sr, s)[0] || null,
        };
        this.shadowRoot = sr;
        return sr;
      },
      scrollIntoView() {},
      focus() {},
      getBoundingClientRect() {
        if (throwOnRect) throw new Error("Hostile node getBoundingClientRect threw");
        return {
          left: rect.left,
          top: rect.top,
          width: rect.width,
          height: rect.height,
          right: rect.left + rect.width,
          bottom: rect.top + rect.height,
        };
      },
      querySelectorAll(s) {
        return queryTree(this, s);
      },
      querySelector(s) {
        return queryTree(this, s)[0] || null;
      },
    };
    return el;
  };

  function matchSimple(el, sel) {
    return String(sel)
      .split(",")
      .map((s) => s.trim())
      .some((p) => {
        if (p === "*") return true;
        if (p === "[data-testid]") return el.hasAttribute("data-testid");
        if (p === "[role]") return el.hasAttribute("role");
        if (p === '[role="button"]') return el.getAttribute("role") === "button";
        if (p === "[contenteditable]") return Boolean(el.isContentEditable);
        if (p.startsWith("#")) return el.id === p.slice(1);
        return el.tagName === p.toUpperCase();
      });
  }

  function queryTree(root, sel) {
    const out = [];
    const walk = (node) => {
      for (const ch of node.children || []) {
        try {
          if (matchSimple(ch, sel)) out.push(ch);
        } catch {}
        walk(ch);
      }
    };
    walk(root);
    return out;
  }

  const doc = {
    nodeType: 9,
    title: "Portal & Budget Test",
    body: null,
    documentElement: null,
    activeElement: null,
    defaultView: null,
    getElementById: () => null,
    querySelectorAll: (s) => queryTree(doc.body, s),
    querySelector: (s) => queryTree(doc.body, s)[0] || null,
  };
  const win = {
    document: doc,
    location: { href: "https://app.example.test/workspace" },
    innerWidth: 1280,
    innerHeight: 800,
    scrollX: 0,
    scrollY: 0,
    frameElement: null,
    Node: { ELEMENT_NODE: 1, TEXT_NODE: 3 },
    CSS: { escape: (s) => String(s) },
    getComputedStyle: (el) => el.style || { display: "block", visibility: "visible", opacity: "1" },
  };
  doc.defaultView = win;
  doc.body = makeEl({ tag: "BODY", rect: { left: 0, top: 0, width: 1280, height: 2400 }, ownerDocument: doc });
  doc.documentElement = doc.body;

  // 1. Hostile node throwing inside walk() must NOT abort snapshot
  doc.body.appendChild(makeEl({ tag: "DIV", throwOnRect: true, ownerDocument: doc }));
  doc.body.appendChild(makeEl({ tag: "DIV", throwOnAttr: true, ownerDocument: doc }));

  // 2. display:contents wrapper & zero-rect portal wrapper must expose children; display:none must prune
  const contentsWrapper = makeEl({
    tag: "DIV",
    rect: { left: 0, top: 0, width: 0, height: 0 },
    style: { display: "contents", visibility: "visible", opacity: "1" },
    ownerDocument: doc,
  });
  const portalWrapper = makeEl({
    tag: "DIV",
    rect: { left: 0, top: 0, width: 0, height: 0 },
    style: { display: "block", visibility: "visible", opacity: "1" },
    ownerDocument: doc,
  });
  const modalDialog = makeEl({
    tag: "DIV",
    attrs: { role: "dialog", "aria-modal": "true", "aria-label": "Confirm Action" },
    rect: { left: 400, top: 200, width: 420, height: 260 },
    ownerDocument: doc,
  });
  const modalConfirmBtn = makeEl({
    tag: "BUTTON",
    attrs: { "data-testid": "modal-confirm" },
    text: "Confirm Deploy",
    rect: { left: 520, top: 380, width: 140, height: 36 },
    ownerDocument: doc,
  });
  modalDialog.appendChild(modalConfirmBtn);
  portalWrapper.appendChild(modalDialog);
  contentsWrapper.appendChild(portalWrapper);
  doc.body.appendChild(contentsWrapper);

  const hiddenWrap = makeEl({
    tag: "DIV",
    style: { display: "none", visibility: "visible", opacity: "1" },
    ownerDocument: doc,
  });
  hiddenWrap.appendChild(makeEl({ tag: "BUTTON", text: "Ghost Hidden Button", ownerDocument: doc }));
  doc.body.appendChild(hiddenWrap);

  // 3. Interactive descendants inside heading & contenteditable textbox must NOT be pruned
  const headingEl = makeEl({ tag: "H1", rect: { left: 40, top: 40, width: 400, height: 36 }, ownerDocument: doc });
  headingEl.appendChild(
    makeEl({ tag: "A", attrs: { href: "/docs" }, text: "Section Permalink", rect: { left: 40, top: 44, width: 140, height: 24 }, ownerDocument: doc }),
  );
  doc.body.appendChild(headingEl);

  const richBox = makeEl({
    tag: "DIV",
    isContentEditable: true,
    rect: { left: 40, top: 100, width: 400, height: 80 },
    ownerDocument: doc,
  });
  richBox.appendChild(
    makeEl({ tag: "BUTTON", text: "Insert Mention", rect: { left: 50, top: 110, width: 110, height: 28 }, ownerDocument: doc }),
  );
  doc.body.appendChild(richBox);

  // 4. Open Shadow DOM button (tested with unified role= resolver)
  const shadowHost = makeEl({ tag: "DIV", rect: { left: 40, top: 220, width: 200, height: 50 }, ownerDocument: doc });
  const sr = shadowHost.attachShadow();
  const shadowSaveBtn = makeEl({
    tag: "BUTTON",
    text: "Publish Changes",
    rect: { left: 50, top: 230, width: 140, height: 32 },
    ownerDocument: doc,
  });
  sr.appendChild(shadowSaveBtn);
  doc.body.appendChild(shadowHost);

  // 5. Offscreen <nav> cluster with 10 offscreen links (should collapse into [+N offscreen nav/footer links])
  const nav = makeEl({ tag: "NAV", rect: { left: 0, top: 1500, width: 1200, height: 200 }, ownerDocument: doc });
  for (let i = 1; i <= 10; i++) {
    nav.appendChild(
      makeEl({
        tag: "A",
        attrs: { href: `/nav-${i}` },
        text: `Footer Link ${i}`,
        rect: { left: 20, top: 1510 + i * 24, width: 120, height: 20 },
        ownerDocument: doc,
      }),
    );
  }
  doc.body.appendChild(nav);

  const ctx = vm.createContext({ ...win, window: win });
  // Tight budget maxElements=10: Tier 1 dialog + in-viewport controls guaranteed, offscreen nav collapsed!
  const snap = vm.runInContext(BUILD_AX_SNAPSHOT_EXPR(10), ctx);
  const text = snap.lines.join("\n");

  assert.match(text, /Confirm Deploy/, "Zero-rect / display:contents portal modal button MUST be exposed (Tier 1)");
  assert.doesNotMatch(text, /Ghost Hidden Button/, "display:none subtree MUST stay pruned");
  assert.match(text, /Section Permalink/, "Interactive link inside heading MUST NOT be pruned");
  assert.match(text, /Insert Mention/, "Interactive button inside textbox MUST NOT be pruned");
  assert.match(text, /\[\+10 offscreen nav\/footer links\]/, "Offscreen nav cluster must collapse cleanly");

  // 6. Unified resolveTargetElement with role=button[name="..."] piercing open Shadow DOM
  const roleRes = vm.runInContext(buildPrepareElementExpr('role=button[name="Publish Changes"]'), ctx);
  assert.equal(roleRes.ok, true);
  assert.equal(roleRes.tag, "BUTTON");

  // 7. Safe 1-shot semantic rebind on detached [N] ONLY when unique visible match === 1
  const confirmLine = snap.lines.find((l) => l.includes("Confirm Deploy"));
  const confirmIdx = Number(/\[(\d+)\]/.exec(confirmLine)[1]);
  assert.ok(ctx.window.__agCuaMeta.has(confirmIdx), "__agCuaMeta must store semantic metadata per [N]");

  // Detach original confirm button and mount ONE replacement with matching role/name/testid
  modalDialog.removeChild(modalConfirmBtn);
  const replacementConfirm = makeEl({
    tag: "BUTTON",
    attrs: { "data-testid": "modal-confirm" },
    text: "Confirm Deploy",
    rect: { left: 525, top: 385, width: 140, height: 36 },
    ownerDocument: doc,
  });
  modalDialog.appendChild(replacementConfirm);
  const reboundRes = vm.runInContext(buildPrepareElementExpr(confirmIdx), ctx);
  assert.equal(reboundRes.ok, true, "Detached [N] must rebind when exactly 1 visible semantic match exists");
  assert.equal(reboundRes.rebound, true);
  assert.equal(reboundRes.rect.x, 525);

  // Now detach again and insert TWO identical visible buttons -> ambiguous -> MUST NOT rebind!
  modalDialog.removeChild(replacementConfirm);
  modalDialog.appendChild(
    makeEl({
      tag: "BUTTON",
      attrs: { "data-testid": "modal-confirm" },
      text: "Confirm Deploy",
      rect: { left: 500, top: 380, width: 120, height: 32 },
      ownerDocument: doc,
    }),
  );
  modalDialog.appendChild(
    makeEl({
      tag: "BUTTON",
      attrs: { "data-testid": "modal-confirm" },
      text: "Confirm Deploy",
      rect: { left: 640, top: 380, width: 120, height: 32 },
      ownerDocument: doc,
    }),
  );
  const ambiguousRes = vm.runInContext(buildPrepareElementExpr(confirmIdx), ctx);
  assert.equal(ambiguousRes.ok, false, "Ambiguous (2 visible matches) detached [N] MUST refuse to guess-rebind");
  assert.match(ambiguousRes.error, /missing or detached/i);

  // Verify buildResolveElementRefExpr returns live DOM element inside Shadow DOM
  const resolvedRef = vm.runInContext(buildResolveElementRefExpr('role=button[name="Publish Changes"]'), ctx);
  assert.equal(resolvedRef, shadowSaveBtn);
});

test("v7 AXDiffTracker: static chrome landmark suppression & non-destructive summary mode", () => {
  const tracker = new AXDiffTracker();
  const baseLines = [
    'Tab "Workspace" url="https://app.example.test/w" scroll=(0,0)',
    '  navigation "Top Nav" @(0,0 1280x60)',
    '    [1] link "Home" @(10,10 60x20)',
    '    [2] link "Docs" @(80,10 60x20)',
    '    [+12 offscreen nav/footer links]',
    '  main @(0,60 1280x700)',
    '    [3] textbox "Notes" value="draft" focused @(40,100 300x40)',
    '    [4] button "Save" @(40,160 80x32)',
    '    [5] text "Item A" @(40,210 120x20)',
    '    [6] text "Item B" @(40,240 120x20)',
    '    [7] text "Item C" @(40,270 120x20)',
    '    [8] text "Item D" @(40,300 120x20)',
    '  contentinfo @(0,900 1280x80)',
    '    [9] link "Privacy" offscreen @(20,920 80x20)',
  ];
  const baseTree = baseLines.join("\n");
  assert.equal(normalizeAXLine('    [9] link "Privacy" offscreen @(20,920 80x20)', true), '    [] link "Privacy" @()');

  const initRes = tracker.format("tab:1", baseTree);
  assert.equal(initRes.isDiff, false);

  // Pure static chrome jitter (cluster count + offscreen toggle + geometry shift) + 1 real change -> compact diff!
  const updatedTree = [
    'Tab "Workspace" url="https://app.example.test/w" scroll=(0,120)',
    '  navigation "Top Nav" @(0,-120 1280x60)',
    '    [1] link "Home" offscreen @(10,-110 60x20)',
    '    [2] link "Docs" offscreen @(80,-110 60x20)',
    '    [+14 offscreen nav/footer links]',
    '  main @(0,-60 1280x700)',
    '    [3] textbox "Notes" value="final" focused @(40,-20 300x40)',
    '    [4] button "Save" @(40,40 80x32)',
    '    [5] text "Item A" @(40,90 120x20)',
    '    [6] text "Item B" @(40,120 120x20)',
    '    [7] text "Item C" @(40,150 120x20)',
    '    [8] text "Item D" @(40,180 120x20)',
    '    [9] alert "Saved successfully" @(900,20 200x40)',
    '  contentinfo @(0,780 1280x80)',
    '    [10] link "Privacy" @(20,800 80x20)',
  ].join("\n");

  // Summary mode must emit compact [Summary] with focused, delta, and alert notice WITHOUT overwriting baseline!
  const sumRes = tracker.format("tab:1", updatedTree, {
    mode: "summary",
    summaryMeta: { title: "Workspace", url: "https://app.example.test/w", scroll: { x: 0, y: 120 } },
  });
  assert.equal(sumRes.isSummary, true);
  assert.match(sumRes.text, /^\[Summary\]/);
  assert.match(sumRes.text, /Focused: \[3\] textbox "Notes" value="final" focused/);
  assert.match(sumRes.text, /Notices: \[9\] alert "Saved successfully"/);
  assert.match(sumRes.text, /\+2\/-1 changed/);

  // Following diff still sees the diff from the original baseline (summary did not clobber baseline)
  const diffRes = tracker.format("tab:1", updatedTree);
  assert.equal(diffRes.isDiff, true);
  assert.match(diffRes.text, /\+\s+\[9\] alert "Saved successfully"/);
  assert.doesNotMatch(diffRes.text, /Privacy/, "Static contentinfo offscreen toggle must not churn diff");
});

test("v7 DataTransfer Upload in Open Shadow DOM & CUAReplRuntime tab.evaluate(fn, arg) + tab.action()", async () => {
  // 1. Open Shadow DOM recursive file-input resolution + { bubbles: true, composed: true } events
  const dispatched = [];
  const fileInput = {
    nodeType: 1,
    tagName: "INPUT",
    type: "file",
    isConnected: true,
    files: [],
    shadowRoot: null,
    children: [],
    getAttribute: (k) => (k === "type" ? "file" : null),
    hasAttribute: () => false,
    matches: (s) => s === 'input[type="file"]' || s === "input",
    dispatchEvent(ev) {
      dispatched.push({ type: ev.type, bubbles: ev.bubbles, composed: ev.composed });
      return true;
    },
    querySelectorAll: () => [],
    querySelector: () => null,
  };
  const shadowHost = {
    nodeType: 1,
    tagName: "UPLOAD-WIDGET",
    id: "uploader",
    isConnected: true,
    children: [],
    shadowRoot: {
      nodeType: 11,
      children: [fileInput],
      querySelector: (s) => (s.includes("file") ? fileInput : null),
      querySelectorAll: () => [fileInput],
    },
    getAttribute: (k) => (k === "id" ? "uploader" : null),
    hasAttribute: (k) => k === "id",
    matches: (s) => s === "#uploader",
    querySelector: () => null,
    querySelectorAll: () => [],
  };
  const doc = {
    nodeType: 9,
    body: {
      nodeType: 1,
      tagName: "BODY",
      children: [shadowHost],
      querySelector: (s) => (s === "#uploader" ? shadowHost : null),
      querySelectorAll: (s) => (s === "#uploader" ? [shadowHost] : [shadowHost]),
    },
    defaultView: { frameElement: null, getComputedStyle: () => ({ display: "block", visibility: "visible", opacity: "1" }) },
    getElementById: (id) => (id === "uploader" ? shadowHost : null),
    querySelector: (s) => (s === "#uploader" ? shadowHost : null),
    querySelectorAll: (s) => (s === "#uploader" ? [shadowHost] : [shadowHost]),
  };
  shadowHost.ownerDocument = doc;
  fileInput.ownerDocument = doc;
  const uploadCtx = vm.createContext({
    window: null,
    document: doc,
    atob: (b64) => Buffer.from(b64, "base64").toString("binary"),
    Uint8Array,
    File: class FakeFile {
      constructor(parts, name, opts) {
        this.parts = parts;
        this.name = name;
        this.type = opts?.type || "";
      }
    },
    DataTransfer: class FakeDataTransfer {
      constructor() {
        const list = [];
        this.files = list;
        this.items = { add: (f) => list.push(f) };
      }
    },
    Event: class FakeEvent {
      constructor(type, opts = {}) {
        this.type = type;
        this.bubbles = Boolean(opts.bubbles);
        this.composed = Boolean(opts.composed);
      }
    },
    CSS: { escape: (s) => s },
  });
  uploadCtx.window = uploadCtx;

  vm.runInContext(buildInitUploadStagingExpr("up-1"), uploadCtx);
  vm.runInContext(buildAppendUploadChunkExpr("up-1", 0, Buffer.from("hello").toString("base64")), uploadCtx);
  const commitRes = vm.runInContext(
    buildCommitDataTransferUploadExpr({
      uploadId: "up-1",
      targetSpec: "#uploader",
      fileMetas: [{ name: "notes.txt", mimeType: "text/plain" }],
    }),
    uploadCtx,
  );
  assert.equal(commitRes.ok, true);
  assert.equal(commitRes.mechanism, "datatransfer_input");
  assert.equal(commitRes.fileCount, 1);
  assert.equal(fileInput.files.length, 1);
  assert.equal(fileInput.files[0].name, "notes.txt");
  assert.deepEqual(dispatched, [
    { type: "input", bubbles: true, composed: true },
    { type: "change", bubbles: true, composed: true },
  ]);

  // 2. CUAReplRuntime tab.evaluate(fn, arg, opts) & tab.action(name, params)
  const calls = [];
  const mockTab = {
    id: "ext-tab-42",
    browserId: "chrome-ext",
    async evaluate(expr, opts) {
      calls.push({ kind: "evaluate", expr, opts });
      return vm.runInNewContext(expr);
    },
    async click(target, opts) {
      calls.push({ kind: "click", target, opts });
      return { ok: true };
    },
    async scroll(target, dir, pages, opts) {
      calls.push({ kind: "scroll", target, dir, pages, opts });
      return { ok: true };
    },
    async getAXState(opts) {
      calls.push({ kind: "getAXState", opts });
      return { stateText: "[Summary] ok" };
    },
  };
  const repl = new CUAReplRuntime({
    macBridge: {},
    browserManager: { async getTab() { return mockTab; } },
    diffTracker: new AXDiffTracker(),
  });
  const res = await repl.execute(`
    const tab = await cua.getTab("ext-tab-42", { emit: false });
    const doubled = await tab.evaluate((payload) => payload.n * 2, { n: 21 });
    const framed = await tab.evaluate(() => 7 + 5, { frame: "f1" });
    const rawStr = await tab.evaluate("3 * 4", { timeoutMs: 2000 });
    await tab.action("click", { element_index: "f1:9", badge: "Click frame" });
    await tab.action({ action: "scroll", direction: "down", pages: 2 });
    return { doubled, framed, rawStr };
  `);
  const parsed = JSON.parse(res.find((c) => c.type === "text" && c.text.includes('"doubled"')).text);
  assert.deepEqual(parsed, { doubled: 42, framed: 12, rawStr: 12 });
  const evalCalls = calls.filter((c) => c.kind === "evaluate");
  const actionCalls = calls.filter((c) => c.kind === "click" || c.kind === "scroll");
  assert.deepEqual({ ...evalCalls[1].opts }, { frame: "f1" });
  assert.deepEqual({ ...evalCalls[2].opts }, { timeoutMs: 2000 });
  assert.equal(actionCalls[0].kind, "click");
  assert.equal(actionCalls[0].target, "f1:9");
  assert.equal(actionCalls[1].kind, "scroll");
  assert.equal(actionCalls[1].dir, "down");
  assert.equal(actionCalls[1].pages, 2);
});

test("v8 Emerald Diffusive Edge Glow, On-Page Annotation Engine (All 9 Primitives + Batch + Trusted-Types CSP) & cua_repl tab.annotate/clearAnnotations", async () => {
  // 1. Strict Trusted-Types DOM factory (throws on any innerHTML/outerHTML/insertAdjacentHTML)
  const elementsById = new Map();
  const winListeners = new Map();
  const docListeners = new Map();
  let svgCreateCount = 0;

  const makeStrictDomNode = (tag, ns = null) => {
    const attrs = new Map();
    const classSet = new Set();
    const listeners = new Map();
    let text = "";
    const node = {
      nodeType: 1,
      namespaceURI: ns,
      tagName: String(tag).toUpperCase(),
      id: "",
      parentElement: null,
      parentNode: null,
      children: [],
      childNodes: [],
      shadowRoot: null,
      isConnected: true,
      style: { cssText: "", display: "", opacity: "", transform: "", left: "", top: "", width: "", height: "" },
      _rect: { left: 140, top: 120, width: 180, height: 42, right: 320, bottom: 162 },
      classList: {
        add: (...c) => c.forEach((k) => classSet.add(k)),
        remove: (...c) => c.forEach((k) => classSet.delete(k)),
        toggle: (k, f) => {
          const on = f === undefined ? !classSet.has(k) : Boolean(f);
          if (on) classSet.add(k);
          else classSet.delete(k);
          return on;
        },
        contains: (k) => classSet.has(k),
      },
      set className(v) {
        classSet.clear();
        String(v || "").split(/\s+/).filter(Boolean).forEach((k) => classSet.add(k));
      },
      get className() {
        return [...classSet].join(" ");
      },
      set textContent(v) {
        text = String(v ?? "");
        if (text === "") {
          node.children = [];
          node.childNodes = [];
        }
      },
      get textContent() {
        if (text) return text;
        return node.children.map((c) => c.textContent || "").join("");
      },
      set innerHTML(_v) {
        throw new Error("Trusted Types CSP violation: innerHTML assignment forbidden");
      },
      set outerHTML(_v) {
        throw new Error("Trusted Types CSP violation: outerHTML assignment forbidden");
      },
      insertAdjacentHTML() {
        throw new Error("Trusted Types CSP violation: insertAdjacentHTML forbidden");
      },
      setAttribute(k, v) {
        const s = String(v);
        attrs.set(k, s);
        if (k === "id") {
          node.id = s;
          elementsById.set(s, node);
        } else if (k === "class") {
          node.className = s;
        }
      },
      getAttribute: (k) => attrs.get(k) ?? null,
      hasAttribute: (k) => attrs.has(k),
      removeAttribute: (k) => attrs.delete(k),
      appendChild(ch) {
        if (ch && typeof ch === "object") {
          ch.parentElement = node;
          ch.parentNode = node;
          ch.isConnected = true;
          node.children.push(ch);
          node.childNodes.push(ch);
          if (ch.id) elementsById.set(ch.id, ch);
        }
        return ch;
      },
      replaceChildren(...items) {
        node.children = [];
        node.childNodes = [];
        for (const it of items) node.appendChild(it);
      },
      remove() {
        node.isConnected = false;
        if (node.id && elementsById.get(node.id) === node) elementsById.delete(node.id);
        if (node.parentElement) {
          node.parentElement.children = node.parentElement.children.filter((c) => c !== node);
          node.parentElement.childNodes = node.parentElement.childNodes.filter((c) => c !== node);
        }
      },
      attachShadow() {
        const sr = makeStrictDomNode("shadow-root");
        sr.nodeType = 11;
        node.shadowRoot = sr;
        return sr;
      },
      addEventListener(type, fn) {
        if (!listeners.has(type)) listeners.set(type, new Set());
        listeners.get(type).add(fn);
      },
      removeEventListener(type, fn) {
        listeners.get(type)?.delete(fn);
      },
      dispatchEvent(ev) {
        for (const fn of [...(listeners.get(ev.type) || [])]) fn(ev);
        return true;
      },
      click() {
        const ev = { type: "click", target: node, preventDefault() {}, stopPropagation() {} };
        node.dispatchEvent(ev);
      },
      getBoundingClientRect: () => ({ ...node._rect }),
      scrollIntoView() {},
      closest(sel) {
        let cur = node;
        while (cur) {
          if (cur.matches?.(sel)) return cur;
          cur = cur.parentElement;
        }
        return null;
      },
      matches(sel) {
        for (const part of String(sel).split(",").map((s) => s.trim())) {
          if (!part) continue;
          if (part.startsWith("#") && node.id === part.slice(1)) return true;
          if (part.startsWith(".") && classSet.has(part.slice(1))) return true;
          const attrM = /^\[([^=\]]+)(?:="([^"]*)")?\]$/.exec(part);
          if (attrM) {
            if (attrM[2] === undefined ? attrs.has(attrM[1]) : attrs.get(attrM[1]) === attrM[2]) return true;
          }
          if (node.tagName.toLowerCase() === part.toLowerCase()) return true;
        }
        return false;
      },
      querySelector(sel) {
        return node.querySelectorAll(sel)[0] || null;
      },
      querySelectorAll(sel) {
        const out = [];
        const walk = (root) => {
          for (const c of root.children || []) {
            if (c.matches?.(sel)) out.push(c);
            walk(c);
          }
        };
        walk(node);
        return out;
      },
    };
    return node;
  };

  const docRoot = makeStrictDomNode("html");
  const body = makeStrictDomNode("body");
  const deployBtn = makeStrictDomNode("button");
  deployBtn.setAttribute("id", "deploy-btn");
  deployBtn.textContent = "Deploy Release";
  deployBtn._rect = { left: 220, top: 180, width: 160, height: 42, right: 380, bottom: 222 };
  const metricsCard = makeStrictDomNode("div");
  metricsCard.setAttribute("id", "metrics-card");
  metricsCard.textContent = "Latency p95: 18ms";
  metricsCard._rect = { left: 540, top: 180, width: 220, height: 80, right: 760, bottom: 260 };
  body.appendChild(deployBtn);
  body.appendChild(metricsCard);
  docRoot.appendChild(body);

  const doc = {
    nodeType: 9,
    documentElement: docRoot,
    body,
    title: "Canary Console",
    createElement: (t) => makeStrictDomNode(t),
    createElementNS: (ns, t) => {
      if (ns === "http://www.w3.org/2000/svg") svgCreateCount++;
      return makeStrictDomNode(t, ns);
    },
    getElementById: (id) => elementsById.get(id) ?? null,
    querySelector: (sel) => docRoot.querySelector(sel),
    querySelectorAll: (sel) => docRoot.querySelectorAll(sel),
    addEventListener: (type, fn) => {
      if (!docListeners.has(type)) docListeners.set(type, new Set());
      docListeners.get(type).add(fn);
    },
    removeEventListener: (type, fn) => {
      docListeners.get(type)?.delete(fn);
    },
    dispatchEvent: (ev) => {
      for (const fn of [...(docListeners.get(ev.type) || [])]) fn(ev);
      return true;
    },
  };
  deployBtn.ownerDocument = doc;
  metricsCard.ownerDocument = doc;

  const vmCtx = vm.createContext({
    window: null,
    document: doc,
    location: { href: "https://console.example.test/canary" },
    innerWidth: 1280,
    innerHeight: 800,
    scrollX: 0,
    scrollY: 0,
    performance: { now: () => 1000 },
    getComputedStyle: () => ({ display: "block", visibility: "visible", opacity: "1", pointerEvents: "auto" }),
    CustomEvent: class CustomEvent {
      constructor(type, opts = {}) {
        this.type = type;
        this.detail = opts.detail;
      }
    },
    MutationObserver: class MutationObserver {
      constructor(cb) { this.cb = cb; }
      observe() {}
      disconnect() {}
    },
    addEventListener: (type, fn) => {
      if (!winListeners.has(type)) winListeners.set(type, new Set());
      winListeners.get(type).add(fn);
    },
    removeEventListener: (type, fn) => {
      winListeners.get(type)?.delete(fn);
    },
    dispatchEvent: (ev) => {
      for (const fn of [...(winListeners.get(ev.type) || [])]) fn(ev);
      return true;
    },
    requestAnimationFrame: (fn) => { fn(1016); return 1; },
    cancelAnimationFrame: () => {},
    setTimeout: () => 1,
    clearTimeout: () => {},
    CSS: { escape: (s) => s },
    Node: { ELEMENT_NODE: 1 },
  });
  vmCtx.window = vmCtx;
  doc.defaultView = vmCtx;
  vmCtx.__agCuaMap = new Map([[1, deployBtn], [2, metricsCard]]);

  // 2. Verify Emerald Diffusive Edge Glow optics (pill-free, zero hard lines, zero cyan-blue)
  const glowRes = vm.runInContext(buildBrowserCursorOverlayExpr({ instant: true, sessionChrome: true }), vmCtx);
  assert.equal(glowRes.ok, true);
  const cursorHost = elementsById.get("__ag_cua_cursor_host__");
  const cursorSr = cursorHost.shadowRoot;
  assert.ok(cursorSr.querySelector(".ag-viewport-shimmer"), "Expected .ag-viewport-shimmer");
  assert.ok(cursorSr.querySelector(".ag-viewport-shimmer-sweep"), "Expected .ag-viewport-shimmer-sweep");
  assert.ok(cursorSr.querySelector(".ag-viewport-aura"), "Expected .ag-viewport-aura");
  assert.equal(cursorSr.querySelector(".ag-session-chrome").getAttribute("data-ag-optics"), "emerald-diffusive");
  assert.equal(cursorSr.querySelector(".ag-session-chrome").getAttribute("data-ag-optics-rev"), "static-diffuse-v3");
  assert.equal(cursorSr.querySelector(".ag-takeover-btn"), null);
  assert.equal(cursorSr.querySelector(".ag-badge"), null);
  const glowCss = cursorSr.querySelector("style").textContent;
  assert.match(glowCss, /#10b981/);
  assert.match(glowCss, /#34d399/);
  assert.match(glowCss, /mask-composite:\s*add/);
  assert.match(glowCss, /filter:\s*blur\(28px\)/);
  assert.match(glowCss, /animation:\s*none;/);
  assert.doesNotMatch(glowCss, /@keyframes\s+(?:agEdgeShimmer|agAuraBreathe)|conic-gradient/i, "Emerald glow must be static with zero shimmer or rotating conic wedges");
  assert.doesNotMatch(glowCss, /inset\s+0\s+0\s+\d+px\s+[1-9]\d*px/i, "Emerald aura must not use positive spread-radius bands that create a bold top line");
  assert.doesNotMatch(glowCss, /padding:\s*2\.5px/, "Emerald glow must have ZERO hard 2.5px cutout");
  assert.doesNotMatch(glowCss, /border:\s*2px\s+solid/i, "Emerald glow must have ZERO border: 2px solid even in reduced-motion");
  assert.doesNotMatch(glowCss, /#38bdf8|#0ea5e9|#818cf8|#bae6fd/i, "Emerald glow must contain ZERO cyan-blue perimeter hexes");

  // 3. Verify browser_annotate engine: batch items[] covering spotlight, arrow, box, circle, underline, freehand, callout
  const batchAnn = vm.runInContext(
    buildAnnotatePageExpr({
      clear_existing: true,
      items: [
        { id: "spot-1", action: "spotlight", element_index: 1, dim: true, label: "Deploy button", detail: "Ship canary to 5%", badge: "1", color: "emerald" },
        { id: "arr-1", action: "arrow", from: { element_index: 1, side: "right" }, to: { element_index: 2, side: "left" }, label: "Watch latency", color: "emerald" },
        { id: "box-1", action: "box", selector: "#metrics-card", label: "SLO panel", color: "amber" },
        { id: "circ-1", action: "circle", region: { x: 210, y: 170, width: 180, height: 60 }, color: "terracotta" },
        { id: "ul-1", action: "underline", selector: "#deploy-btn", color: "emerald" },
        { id: "fh-1", action: "freehand", points: [[0.15, 0.2], [0.22, 0.25], [0.3, 0.21]], stroke_width: 3, color: "slate" },
        { id: "pin-1", action: "callout", x: 650, y: 220, badge: "2", label: "Check p95", detail: "Stay below 45ms" },
      ],
    }),
    vmCtx,
  );
  assert.equal(batchAnn.ok, true);
  assert.equal(batchAnn.count, 7);
  assert.ok(svgCreateCount >= 10, "Annotation engine must build pure SVG via createElementNS (zero innerHTML)");
  const annHost = elementsById.get("__ag-annotation-host");
  assert.ok(annHost, "Expected #__ag-annotation-host mounted");
  assert.equal(annHost.getAttribute("data-ag-cua-ignore"), "true");
  const annCss = annHost.shadowRoot.querySelector("style").textContent;
  assert.match(annCss, /pointer-events:\s*none\s*!important/);
  assert.ok(annHost.shadowRoot.querySelector("feGaussianBlur"), "Dim spotlight must use feathered SVG feGaussianBlur scrim");

  // AX tree snapshot MUST exclude #__ag-annotation-host
  const axSnap = vm.runInContext(BUILD_AX_SNAPSHOT_EXPR(), vmCtx);
  assert.doesNotMatch(axSnap.lines.join("\n"), /__ag-annotation-host|Watch latency|Deploy button/);

  // Auto-hide / restore around default screenshots
  const hideAnn = vm.runInContext(buildSetAnnotationsTemporarilyHiddenExpr(true), vmCtx);
  assert.equal(hideAnn.wasPresent, true);
  assert.equal(annHost.style.display, "none");
  vm.runInContext(buildSetAnnotationsTemporarilyHiddenExpr(false), vmCtx);
  assert.equal(annHost.style.display, "");

  // Selective clear by id
  const afterPartialClear = vm.runInContext(buildClearAnnotationsExpr({ id: "fh-1" }), vmCtx);
  assert.equal(afterPartialClear.ok, true);
  assert.equal(afterPartialClear.count, 6);

  // Tour mode + Escape dismissal
  const tourRes = vm.runInContext(
    buildAnnotatePageExpr({
      action: "tour",
      clear_existing: true,
      steps: [
        { element_index: 1, label: "Step 1: Deploy", detail: "Trigger canary rollout", arrow: true, dim: true },
        { element_index: 2, label: "Step 2: Verify SLO", detail: "Check error rate & p95" },
      ],
    }),
    vmCtx,
  );
  assert.equal(tourRes.ok, true);
  assert.deepEqual(JSON.parse(JSON.stringify(tourRes.activeTour)), { index: 0, total: 2 });
  const stateSnap = vm.runInContext(buildGetAnnotationStateExpr(), vmCtx);
  assert.equal(stateSnap.count, 2, "Tour step with arrow: true renders both spotlight and curved arrow");
  assert.deepEqual(JSON.parse(JSON.stringify(stateSnap.activeTour)), { index: 0, total: 2 });

  // Pressing Escape on document clears annotations and unmounts #__ag-annotation-host
  doc.dispatchEvent({ type: "keydown", key: "Escape", preventDefault() {}, stopPropagation() {} });
  assert.equal(elementsById.has("__ag-annotation-host"), false, "Escape must dismiss and unmount #__ag-annotation-host");

  // 4. CUAReplRuntime exposes tab.annotate(spec), tab.clearAnnotations(opts), and includeAnnotations on getScreenshot
  const replCalls = [];
  const replTab = {
    id: "ext-tab-88",
    browserId: "chrome-ext",
    async getAXState() {
      return { stateText: "[Summary] ok" };
    },
    async annotate(spec) {
      replCalls.push({ kind: "annotate", spec });
      return { ok: true, count: 1, ids: ["a1"] };
    },
    async clearAnnotations(opts) {
      replCalls.push({ kind: "clearAnnotations", opts });
      return { ok: true, count: 0, ids: [] };
    },
    async getScreenshot(opts) {
      replCalls.push({ kind: "getScreenshot", opts });
      return {
        base64: Buffer.from("jpeg").toString("base64"),
        bytes: Buffer.from("jpeg"),
        mimeType: "image/jpeg",
      };
    },
  };
  const repl = new CUAReplRuntime({
    macBridge: {},
    browserManager: { async getTab() { return replTab; } },
    diffTracker: new AXDiffTracker(),
  });
  const replOut = await repl.execute(`
    const tab = await cua.getTab("ext-tab-88", { emit: false });
    const a = await tab.annotate({ action: "spotlight", elementIndex: 1, clearExisting: true, scrollIntoView: true, label: "Go" });
    await tab.getScreenshot({ includeAnnotations: true, emit: false });
    const c = await tab.clearAnnotations({ id: "a1" });
    return { count: a.count, cleared: c.count };
  `);
  const parsedOut = JSON.parse(replOut.find((c) => c.type === "text" && c.text.includes('"cleared"')).text);
  assert.deepEqual(parsedOut, { count: 1, cleared: 0 });
  assert.equal(replCalls[0].kind, "annotate");
  assert.equal(replCalls[0].spec.element_index, 1, "tab.annotate must normalize camelCase elementIndex -> element_index");
  assert.equal(replCalls[0].spec.clear_existing, true);
  assert.equal(replCalls[1].kind, "getScreenshot");
  assert.equal(replCalls[1].opts.includeAnnotations, true);
  assert.equal(replCalls[2].kind, "clearAnnotations");
  assert.equal(replCalls[2].opts.id, "a1");
});

test("v9 Editorial Ink On-Page Overlay Contracts: Seeded PRNG Determinism, Non-Isolating Static Host, Blend-Mode Highlighter, Luminance Theme & Zero-Ring Vellum/Obsidian Notes", () => {
  const createOverlayVm = (bodyBg) => {
    const elementsById = new Map();
    const makeNode = (tag, ns = null) => {
      const attrs = new Map();
      const cls = new Set();
      let txt = "";
      const node = {
        nodeType: 1,
        namespaceURI: ns,
        tagName: String(tag).toUpperCase(),
        id: "",
        parentElement: null,
        parentNode: null,
        children: [],
        childNodes: [],
        shadowRoot: null,
        isConnected: true,
        style: { cssText: "", display: "", opacity: "", transform: "", left: "", top: "", width: "", height: "" },
        _rect: { left: 120, top: 180, width: 170, height: 40, right: 290, bottom: 220 },
        classList: {
          add: (...c) => c.forEach((k) => cls.add(k)),
          remove: (...c) => c.forEach((k) => cls.delete(k)),
          toggle: (k, f) => {
            const on = f === undefined ? !cls.has(k) : Boolean(f);
            if (on) cls.add(k);
            else cls.delete(k);
            return on;
          },
          contains: (k) => cls.has(k),
        },
        set className(v) {
          cls.clear();
          String(v || "").split(/\s+/).filter(Boolean).forEach((k) => cls.add(k));
        },
        get className() {
          return [...cls].join(" ");
        },
        set textContent(v) {
          txt = String(v ?? "");
          if (txt === "") {
            node.children = [];
            node.childNodes = [];
          }
        },
        get textContent() {
          return txt || node.children.map((c) => c.textContent || "").join("");
        },
        set innerHTML(_v) {
          throw new Error("Trusted Types violation: innerHTML forbidden");
        },
        set outerHTML(_v) {
          throw new Error("Trusted Types violation: outerHTML forbidden");
        },
        setAttribute(k, v) {
          attrs.set(k, String(v));
          if (k === "id") {
            node.id = String(v);
            elementsById.set(node.id, node);
          } else if (k === "class") {
            node.className = String(v);
          }
        },
        getAttribute: (k) => (k === "id" ? node.id || null : attrs.get(k) ?? null),
        hasAttribute: (k) => attrs.has(k) || (k === "id" && Boolean(node.id)),
        removeAttribute: (k) => attrs.delete(k),
        appendChild(ch) {
          ch.parentElement = node;
          ch.parentNode = node;
          node.children.push(ch);
          node.childNodes.push(ch);
          if (ch.id) elementsById.set(ch.id, ch);
          return ch;
        },
        remove() {
          if (node.parentNode) {
            node.parentNode.children = node.parentNode.children.filter((x) => x !== node);
            node.parentNode.childNodes = node.parentNode.childNodes.filter((x) => x !== node);
          }
          if (node.id && elementsById.get(node.id) === node) elementsById.delete(node.id);
        },
        attachShadow() {
          const sr = makeNode("shadow-root");
          sr.host = node;
          node.shadowRoot = sr;
          return sr;
        },
        addEventListener() {},
        removeEventListener() {},
        getBoundingClientRect: () => ({ ...node._rect }),
        matches(sel) {
          for (const part of String(sel).split(",").map((s) => s.trim())) {
            if (!part) continue;
            if (part.startsWith("#")) {
              if (node.id === part.slice(1)) return true;
            } else if (part.startsWith(".")) {
              if (part.slice(1).split(".").every((t) => cls.has(t))) return true;
            } else if (node.tagName.toLowerCase() === part.toLowerCase()) {
              return true;
            }
          }
          return false;
        },
        querySelector(sel) {
          return node.querySelectorAll(sel)[0] || null;
        },
        querySelectorAll(sel) {
          const out = [];
          const walk = (root) => {
            for (const ch of root.children || []) {
              if (ch.matches?.(sel)) out.push(ch);
              walk(ch);
            }
          };
          walk(node);
          return out;
        },
      };
      return node;
    };

    const docRoot = makeNode("html");
    const body = makeNode("body");
    docRoot.appendChild(body);
    const btn = makeNode("button");
    btn.setAttribute("id", "deploy-btn");
    btn.textContent = "Promote Canary";
    btn._rect = { left: 720, top: 140, width: 150, height: 42, right: 870, bottom: 182 };
    body.appendChild(btn);
    const kpi = makeNode("div");
    kpi.setAttribute("id", "slo-p95-badge");
    kpi.textContent = "18.4 ms";
    kpi._rect = { left: 110, top: 320, width: 112, height: 34, right: 222, bottom: 354 };
    body.appendChild(kpi);

    const doc = {
      documentElement: docRoot,
      body,
      createElement: (t) => makeNode(t),
      createElementNS: (ns, t) => makeNode(t, ns),
      getElementById: (id) => elementsById.get(id) ?? null,
      querySelector: (sel) => docRoot.querySelector(sel),
      querySelectorAll: (sel) => docRoot.querySelectorAll(sel),
      elementFromPoint: () => body,
      addEventListener() {},
      removeEventListener() {},
    };
    const ctx = vm.createContext({
      window: null,
      document: doc,
      innerWidth: 1020,
      innerHeight: 640,
      scrollX: 0,
      scrollY: 0,
      performance: { now: () => 1000 },
      getComputedStyle: (el) => ({
        display: "block",
        visibility: "visible",
        opacity: "1",
        pointerEvents: "auto",
        backgroundColor: el === body || el === docRoot ? bodyBg : "rgba(0, 0, 0, 0)",
        borderTopWidth: "0px",
        borderRightWidth: "0px",
        borderBottomWidth: "0px",
        borderLeftWidth: "0px",
      }),
      matchMedia: () => ({ matches: false }),
      requestAnimationFrame: (fn) => { fn(1016); return 1; },
      cancelAnimationFrame: () => {},
      setTimeout: () => 1,
      clearTimeout: () => {},
      addEventListener() {},
      removeEventListener() {},
      Node: { ELEMENT_NODE: 1 },
    });
    ctx.window = ctx;
    doc.defaultView = ctx;
    return { ctx, elementsById };
  };

  const spec = {
    clear_existing: true,
    items: [
      { id: "spot-deploy", action: "spotlight", selector: "#deploy-btn", dim: true, badge: "1", label: "Promote Canary", detail: "Shift 5% edge traffic.", color: "emerald" },
      { id: "arr-kpi-deploy", action: "arrow", from: { selector: "#slo-p95-badge", side: "top" }, to: { selector: "#deploy-btn", side: "left" }, label: "Check SLO first", color: "emerald" },
      { id: "circ-kpi", action: "circle", selector: "#slo-p95-badge", color: "amber" },
      { id: "ul-deploy", action: "underline", selector: "#deploy-btn", color: "amber" },
      { id: "fh-trend", action: "freehand", points: [[0.55, 0.56], [0.68, 0.50], [0.82, 0.54]], stroke_width: 3.1, color: "terracotta" },
    ],
  };

  // 1. Light page theme + deterministic seeded PRNG (identical paths across independent renders)
  const vmLightA = createOverlayVm("rgb(255, 255, 255)");
  const vmLightB = createOverlayVm("rgb(255, 255, 255)");
  const resA = vm.runInContext(buildAnnotatePageExpr(spec), vmLightA.ctx);
  const resB = vm.runInContext(buildAnnotatePageExpr(spec), vmLightB.ctx);
  assert.equal(resA.ok, true);
  assert.equal(resA.count, 5);
  assert.equal(resB.count, 5);

  const hostA = vmLightA.elementsById.get("__ag-annotation-host");
  const hostB = vmLightB.elementsById.get("__ag-annotation-host");
  const pathsA = hostA.shadowRoot.querySelectorAll("path").map((p) => p.getAttribute("d"));
  const pathsB = hostB.shadowRoot.querySelectorAll("path").map((p) => p.getAttribute("d"));
  assert.ok(pathsA.length >= 10, "Editorial Ink primitives must emit multi-pass hand-drawn SVG paths");
  assert.deepEqual(pathsA, pathsB, "Deterministic seeded PRNG must produce identical SVG path geometry across runs");

  // 2. Non-isolating static host + root, blend-mode highlighter layer, zero <marker> arrow triangles
  assert.match(hostA.style.cssText, /position:\s*static/i, "#__ag-annotation-host must stay position:static (zero stacking-context trap)");
  assert.doesNotMatch(hostA.style.cssText, /position:\s*fixed|z-index:|contain:\s*paint/i, "#__ag-annotation-host must not create a stacking context");
  const rootA = hostA.shadowRoot.querySelector(".ag-ann-root");
  assert.equal(rootA.getAttribute("data-theme"), "light", "White page must resolve data-theme='light'");
  const hlSvgA = hostA.shadowRoot.querySelector(".ag-ann-hl-svg");
  assert.ok(hlSvgA, "Must mount dedicated .ag-ann-hl-svg highlighter layer");
  assert.ok(hlSvgA.querySelectorAll("path").length >= 1, "underline action must render slanted chisel-tip ribbon in .ag-ann-hl-svg");
  assert.equal(hostA.shadowRoot.querySelector("marker"), null, "Arrows must use two-stroke open calligraphic V-heads (zero <marker> triangles)");

  // 3. Zero-border, zero-ring, zero-inset-hairline vellum/obsidian CSS + italic zero-padded badge "01"
  const annCss = hostA.shadowRoot.querySelector("style").textContent;
  assert.match(annCss, /\.ag-ann-hl-svg\s*\{[\s\S]*mix-blend-mode:\s*multiply/i);
  assert.match(annCss, /\.ag-ann-root\[data-theme="dark"\]\s*\.ag-ann-hl-svg\s*\{[\s\S]*mix-blend-mode:\s*screen/i);
  assert.doesNotMatch(annCss, /\bborder:\s*[1-9]\d*(?:\.\d+)?px\s+solid/i, "Annotation CSS must have zero solid box borders");
  assert.doesNotMatch(annCss, /0\s+0\s+0\s+(?:0?\.[1-9]|[1-9](?:\.\d+)?)px/, "Annotation CSS must have zero 0 0 0 Npx outline rings");
  assert.doesNotMatch(annCss, /inset\s+0\s+(?:0?\.[5-9]|1(?:\.0+)?)px\s+0/, "Annotation CSS must have zero inset shadow hairlines");
  const badgeTexts = hostA.shadowRoot.querySelectorAll(".ag-ann-badge-num").map((b) => b.textContent.trim());
  assert.ok(badgeTexts.includes("01"), `Numeric badge '1' must format as zero-padded editorial index '01', got ${JSON.stringify(badgeTexts)}`);

  // 4. Dark page luminance detection
  const vmDark = createOverlayVm("rgb(13, 15, 18)");
  vm.runInContext(buildAnnotatePageExpr(spec), vmDark.ctx);
  const rootDark = vmDark.elementsById.get("__ag-annotation-host").shadowRoot.querySelector(".ag-ann-root");
  assert.equal(rootDark.getAttribute("data-theme"), "dark", "Dark #0d0f12 page must resolve data-theme='dark'");
});

test("v11 Ephemeral Spatial Annotation Engine: Strict Singleton, Target/Rect Deduplication, Zero-Collision Solver, Action-Bound Auto-Resolve, Click-Outside Dismissal, Per-Note Close, 60fps Drag + Live Editorial Ink Tether & Smart Minimal Whisper Bar", () => {
  const createInteractiveSpatialVm = () => {
    const docListeners = new Map();
    const winListeners = new Map();
    const pendingTimers = new Map();
    let timerSeq = 1;

    const makeNode = (tag, ns = null) => {
      const attrs = new Map();
      const cls = new Set();
      const listeners = new Map();
      let txt = "";
      const node = {
        nodeType: 1,
        namespaceURI: ns,
        tagName: String(tag).toUpperCase(),
        id: "",
        type: "",
        parentElement: null,
        parentNode: null,
        children: [],
        childNodes: [],
        shadowRoot: null,
        isConnected: true,
        style: { cssText: "", display: "", opacity: "", transform: "", left: "", top: "", width: "", height: "", marginRight: "", background: "", color: "" },
        _rect: { left: 120, top: 140, width: 160, height: 42, right: 280, bottom: 182 },
        _computedStyle: null,
        classList: {
          add: (...c) => c.forEach((k) => cls.add(k)),
          remove: (...c) => c.forEach((k) => cls.delete(k)),
          toggle: (k, f) => {
            const on = f === undefined ? !cls.has(k) : Boolean(f);
            if (on) cls.add(k);
            else cls.delete(k);
            return on;
          },
          contains: (k) => cls.has(k),
        },
        set className(v) {
          cls.clear();
          String(v || "").split(/\s+/).filter(Boolean).forEach((k) => cls.add(k));
        },
        get className() {
          return [...cls].join(" ");
        },
        set textContent(v) {
          txt = String(v ?? "");
          if (txt === "") {
            node.children = [];
            node.childNodes = [];
          }
        },
        get textContent() {
          return txt || node.children.map((c) => c.textContent || "").join("");
        },
        set innerHTML(_v) {
          throw new Error("Trusted Types CSP violation: innerHTML forbidden");
        },
        set outerHTML(_v) {
          throw new Error("Trusted Types CSP violation: outerHTML forbidden");
        },
        insertAdjacentHTML() {
          throw new Error("Trusted Types CSP violation: insertAdjacentHTML forbidden");
        },
        setAttribute(k, v) {
          const s = String(v);
          attrs.set(k, s);
          if (k === "id") node.id = s;
          else if (k === "class") node.className = s;
          else if (k === "type") node.type = s;
        },
        getAttribute: (k) => (k === "id" ? node.id || null : attrs.get(k) ?? null),
        hasAttribute: (k) => attrs.has(k) || (k === "id" && Boolean(node.id)),
        removeAttribute: (k) => attrs.delete(k),
        appendChild(ch) {
          if (ch && typeof ch === "object") {
            ch.parentElement = node;
            ch.parentNode = node;
            ch.isConnected = true;
            node.children.push(ch);
            node.childNodes.push(ch);
          }
          return ch;
        },
        removeChild(ch) {
          node.children = node.children.filter((c) => c !== ch);
          node.childNodes = node.childNodes.filter((c) => c !== ch);
          if (ch) {
            ch.parentElement = null;
            ch.parentNode = null;
            ch.isConnected = false;
          }
          return ch;
        },
        remove() {
          node.isConnected = false;
          if (node.parentNode) {
            node.parentNode.children = node.parentNode.children.filter((c) => c !== node);
            node.parentNode.childNodes = node.parentNode.childNodes.filter((c) => c !== node);
          }
          node.parentElement = null;
          node.parentNode = null;
        },
        contains(target) {
          let cur = target;
          while (cur) {
            if (cur === node) return true;
            cur = cur.parentElement;
          }
          return false;
        },
        getRootNode() {
          let cur = node;
          while (cur.parentElement) cur = cur.parentElement;
          return cur;
        },
        attachShadow() {
          const sr = makeNode("shadow-root");
          sr.nodeType = 11;
          sr.host = node;
          node.shadowRoot = sr;
          return sr;
        },
        addEventListener(type, fn) {
          if (!listeners.has(type)) listeners.set(type, new Set());
          listeners.get(type).add(fn);
        },
        removeEventListener(type, fn) {
          listeners.get(type)?.delete(fn);
        },
        dispatchEvent(ev) {
          const eventObj = typeof ev === "string" ? { type: ev, target: node } : { target: node, ...ev };
          if (!eventObj.preventDefault) eventObj.preventDefault = () => {};
          if (!eventObj.stopPropagation) eventObj.stopPropagation = () => {};
          for (const fn of [...(listeners.get(eventObj.type) || [])]) fn(eventObj);
          return true;
        },
        getBoundingClientRect() {
          if (cls.has("ag-ann-card")) {
            const left = parseFloat(node.style.left) || 0;
            const top = parseFloat(node.style.top) || 0;
            const w = cls.has("ag-ann-micro") ? 136 : 210;
            const h = cls.has("ag-ann-micro") ? 28 : 72;
            return { left, top, right: left + w, bottom: top + h, width: w, height: h };
          }
          return { ...node._rect };
        },
        scrollIntoView() {},
        closest(sel) {
          let cur = node;
          while (cur) {
            if (cur.matches?.(sel)) return cur;
            cur = cur.parentElement;
          }
          return null;
        },
        matches(sel) {
          for (const part of String(sel).split(",").map((s) => s.trim())) {
            if (!part) continue;
            if (part.startsWith("#")) {
              if (node.id === part.slice(1)) return true;
            } else if (part.startsWith(".")) {
              if (part.slice(1).split(".").every((t) => cls.has(t))) return true;
            } else {
              const attrM = /^\[([^=\]]+)(?:="([^"]*)")?\]$/.exec(part);
              if (attrM) {
                const val = node.getAttribute(attrM[1]);
                if (attrM[2] === undefined ? val !== null : val === attrM[2]) return true;
              } else if (node.tagName.toLowerCase() === part.toLowerCase()) {
                return true;
              }
            }
          }
          return false;
        },
        querySelector(sel) {
          return node.querySelectorAll(sel)[0] || null;
        },
        querySelectorAll(sel) {
          const out = [];
          const walk = (root) => {
            for (const c of root.children || []) {
              if (c.matches?.(sel)) out.push(c);
              walk(c);
            }
          };
          walk(node);
          return out;
        },
      };
      return node;
    };

    const docRoot = makeNode("html");
    const body = makeNode("body");
    docRoot.appendChild(body);

    const stickyHeader = makeNode("header");
    stickyHeader.setAttribute("id", "top-nav");
    stickyHeader._rect = { left: 0, top: 0, width: 1200, height: 54, right: 1200, bottom: 54 };
    stickyHeader._computedStyle = { display: "flex", visibility: "visible", opacity: "1", position: "fixed", backgroundColor: "rgb(255, 255, 255)" };
    body.appendChild(stickyHeader);

    const btnA = makeNode("button");
    btnA.setAttribute("id", "btn-deploy");
    btnA.textContent = "Deploy Release";
    btnA._rect = { left: 100, top: 72, width: 140, height: 38, right: 240, bottom: 110 };
    body.appendChild(btnA);

    const btnB = makeNode("button");
    btnB.setAttribute("id", "btn-pause");
    btnB.textContent = "Pause Rollout";
    btnB._rect = { left: 256, top: 72, width: 132, height: 38, right: 388, bottom: 110 };
    body.appendChild(btnB);

    const btnC = makeNode("button");
    btnC.setAttribute("id", "btn-rollback");
    btnC.textContent = "Rollback";
    btnC._rect = { left: 404, top: 72, width: 116, height: 38, right: 520, bottom: 110 };
    body.appendChild(btnC);

    const textInput = makeNode("input");
    textInput.setAttribute("id", "audit-note");
    textInput.setAttribute("type", "text");
    textInput._rect = { left: 540, top: 72, width: 220, height: 38, right: 760, bottom: 110 };
    body.appendChild(textInput);

    const regionSelect = makeNode("select");
    regionSelect.setAttribute("id", "region-select");
    regionSelect._rect = { left: 780, top: 72, width: 150, height: 38, right: 930, bottom: 110 };
    body.appendChild(regionSelect);

    const passiveMetric = makeNode("div");
    passiveMetric.setAttribute("id", "metric-p95");
    passiveMetric.textContent = "p95 Latency: 18.4 ms";
    passiveMetric._rect = { left: 140, top: 260, width: 220, height: 76, right: 360, bottom: 336 };
    body.appendChild(passiveMetric);

    const doc = {
      nodeType: 9,
      documentElement: docRoot,
      body,
      createElement: (t) => makeNode(t),
      createElementNS: (ns, t) => makeNode(t, ns),
      getElementById: (id) => docRoot.querySelector(`#${id}`),
      querySelector: (sel) => docRoot.querySelector(sel),
      querySelectorAll: (sel) => docRoot.querySelectorAll(sel),
      elementFromPoint: () => body,
      addEventListener: (type, fn) => {
        if (!docListeners.has(type)) docListeners.set(type, new Set());
        docListeners.get(type).add(fn);
      },
      removeEventListener: (type, fn) => {
        docListeners.get(type)?.delete(fn);
      },
      dispatchEvent: (ev) => {
        const eventObj = typeof ev === "string" ? { type: ev, target: body } : ev;
        for (const fn of [...(docListeners.get(eventObj.type) || [])]) fn(eventObj);
        return true;
      },
    };
    for (const el of [stickyHeader, btnA, btnB, btnC, textInput, regionSelect, passiveMetric]) {
      el.ownerDocument = doc;
    }

    const flushTimers = () => {
      const entries = [...pendingTimers.entries()];
      pendingTimers.clear();
      for (const [, fn] of entries) fn();
    };

    const ctx = vm.createContext({
      window: null,
      document: doc,
      innerWidth: 1200,
      innerHeight: 760,
      scrollX: 0,
      scrollY: 0,
      performance: { now: () => 1000 },
      Event: class Event { constructor(type) { this.type = type; } },
      CustomEvent: class CustomEvent { constructor(type, opts = {}) { this.type = type; this.detail = opts.detail; } },
      PointerEvent: function PointerEvent() {},
      getComputedStyle: (el) =>
        el?._computedStyle || {
          display: "block",
          visibility: "visible",
          opacity: "1",
          position: "static",
          pointerEvents: "auto",
          backgroundColor: el === body || el === docRoot ? "rgb(250, 249, 245)" : "rgba(0, 0, 0, 0)",
          borderTopWidth: "0px",
        },
      matchMedia: () => ({ matches: false }),
      MutationObserver: class MutationObserver { observe() {} disconnect() {} },
      requestAnimationFrame: (fn) => { fn(1016); return 1; },
      cancelAnimationFrame: () => {},
      setTimeout: (fn) => {
        const id = timerSeq++;
        pendingTimers.set(id, fn);
        return id;
      },
      clearTimeout: (id) => {
        pendingTimers.delete(id);
      },
      addEventListener: (type, fn) => {
        if (!winListeners.has(type)) winListeners.set(type, new Set());
        winListeners.get(type).add(fn);
      },
      removeEventListener: (type, fn) => {
        winListeners.get(type)?.delete(fn);
      },
      dispatchEvent: (ev) => {
        for (const fn of [...(winListeners.get(ev.type) || [])]) fn(ev);
        return true;
      },
      CSS: { escape: (s) => s },
      Node: { ELEMENT_NODE: 1 },
    });
    ctx.window = ctx;
    doc.defaultView = ctx;
    return { ctx, doc, docRoot, body, btnA, btnB, btnC, textInput, regionSelect, passiveMetric, flushTimers, makeNode };
  };

  // 1. Strict Singleton Host Enforcement: pre-existing duplicate stale hosts are all swept cleanly
  {
    const env = createInteractiveSpatialVm();
    const stale1 = env.makeNode("div");
    stale1.setAttribute("id", "__ag-annotation-host");
    const stale2 = env.makeNode("div");
    stale2.setAttribute("id", "__ag-annotation-host");
    env.docRoot.appendChild(stale1);
    env.docRoot.appendChild(stale2);
    assert.equal(env.doc.querySelectorAll("#__ag-annotation-host").length, 2);

    const res = vm.runInContext(
      buildAnnotatePageExpr({ action: "spotlight", selector: "#btn-deploy", label: "Deploy", color: "emerald" }),
      env.ctx,
    );
    assert.equal(res.ok, true);
    assert.equal(env.doc.querySelectorAll("#__ag-annotation-host").length, 1, "Must enforce strictly 1 #__ag-annotation-host");

    // Smart minimal whisper bar: hidden for single annotation with card!
    const sr = env.doc.getElementById("__ag-annotation-host").shadowRoot;
    assert.equal(sr.querySelector(".ag-ann-whisper").style.display, "none", "Single card annotation must NOT show redundant bottom whisper bar");
  }

  // 2. Target & Coordinate Deduplication (same element, same action OR dual note-bearing actions, near-identical rect/point)
  {
    const env = createInteractiveSpatialVm();
    const r1 = vm.runInContext(
      buildAnnotatePageExpr({ action: "spotlight", selector: "#btn-deploy", label: "First label", color: "emerald" }),
      env.ctx,
    );
    assert.equal(r1.count, 1);

    // Repeat spotlight on same button with clear_existing: false -> MUST update in-place, NOT spawn a 2nd popup!
    const r2 = vm.runInContext(
      buildAnnotatePageExpr({ action: "spotlight", selector: "#btn-deploy", label: "Updated label", color: "amber" }),
      env.ctx,
    );
    assert.equal(r2.count, 1, "Repeated spotlight on same element must deduplicate in-place");
    const sr = env.doc.getElementById("__ag-annotation-host").shadowRoot;
    assert.equal(sr.querySelectorAll(".ag-ann-card").length, 1);
    assert.match(sr.querySelector(".ag-ann-label").textContent, /Updated label/);

    // Callout WITH note on same element -> MUST deduplicate in-place instead of stacking 2 cards!
    const r3 = vm.runInContext(
      buildAnnotatePageExpr({ action: "callout", selector: "#btn-deploy", label: "Callout replaces note" }),
      env.ctx,
    );
    assert.equal(r3.count, 1, "Note-bearing callout on same element as spotlight must deduplicate in-place");

    // Point callout deduplication within 16px
    vm.runInContext(buildAnnotatePageExpr({ clear_existing: true, action: "callout", x: 320, y: 240, label: "Pin A" }), env.ctx);
    const rPin = vm.runInContext(
      buildAnnotatePageExpr({ action: "callout", x: 328, y: 247, label: "Pin A Updated" }),
      env.ctx,
    );
    assert.equal(rPin.count, 1, "Point callouts within 16px must deduplicate in-place");

    // Region deduplication within 16px
    vm.runInContext(
      buildAnnotatePageExpr({ clear_existing: true, action: "box", region: { x: 100, y: 200, width: 180, height: 50 }, label: "Box A" }),
      env.ctx,
    );
    const rReg = vm.runInContext(
      buildAnnotatePageExpr({ action: "box", region: { x: 106, y: 204, width: 175, height: 48 }, label: "Box A Updated" }),
      env.ctx,
    );
    assert.equal(rReg.count, 1, "Region annotations within 16px must deduplicate in-place");
  }

  // 3. Zero-Collision Spatial Layout + Sticky Header Awareness + Multi-Note Whisper Bar
  {
    const env = createInteractiveSpatialVm();
    const res = vm.runInContext(
      buildAnnotatePageExpr({
        clear_existing: true,
        items: [
          { id: "c1", action: "spotlight", selector: "#btn-deploy", label: "Deploy", detail: "Ship 25%" },
          { id: "c2", action: "spotlight", selector: "#btn-pause", label: "Pause", detail: "Freeze traffic" },
          { id: "c3", action: "spotlight", selector: "#btn-rollback", label: "Rollback", detail: "Revert edge" },
        ],
      }),
      env.ctx,
    );
    assert.equal(res.count, 3);
    const sr = env.doc.getElementById("__ag-annotation-host").shadowRoot;
    const cards = sr.querySelectorAll(".ag-ann-card");
    assert.equal(cards.length, 3);
    const rects = cards.map((c) => c.getBoundingClientRect());
    for (const r of rects) {
      assert.ok(r.top >= 62, `Card top (${r.top}) must stay below 54px sticky top navbar`);
    }
    for (let i = 0; i < rects.length; i++) {
      for (let j = i + 1; j < rects.length; j++) {
        const ix = Math.max(0, Math.min(rects[i].right, rects[j].right) - Math.max(rects[i].left, rects[j].left));
        const iy = Math.max(0, Math.min(rects[i].bottom, rects[j].bottom) - Math.max(rects[i].top, rects[j].top));
        assert.equal(ix * iy, 0, `Clustered notes ${i} and ${j} must have ZERO overlap`);
      }
    }
    assert.equal(sr.querySelector(".ag-ann-whisper").style.display, "inline-flex", "2+ annotations must show minimal Clear all whisper bar");
  }

  // 4. Action-Bound Auto-Resolve (button click, text input typing, select change, tour step advance) NEVER eating user events
  {
    const env = createInteractiveSpatialVm();
    vm.runInContext(
      buildAnnotatePageExpr({ clear_existing: true, action: "spotlight", selector: "#btn-deploy", label: "Promote" }),
      env.ctx,
    );
    const sr = env.doc.getElementById("__ag-annotation-host").shadowRoot;
    const card = sr.querySelector(".ag-ann-card");
    assert.equal(card.getAttribute("data-ann-dismiss"), "action");
    assert.match(card.querySelector(".ag-ann-cue").textContent, /Click to resolve/);

    // Clicking unrelated whitespace does NOT dismiss an action-bound note
    env.doc.dispatchEvent({ type: "pointerdown", button: 0, target: env.body, preventDefault() {}, stopPropagation() {} });
    env.flushTimers();
    assert.ok(env.doc.getElementById("__ag-annotation-host"), "Action-bound note must remain when clicking unrelated whitespace");

    // Clicking the target button resolves cleanly WITHOUT swallowing the click!
    let prevented = false;
    let stopped = false;
    env.doc.dispatchEvent({
      type: "click",
      target: env.btnA,
      preventDefault() { prevented = true; },
      stopPropagation() { stopped = true; },
    });
    assert.equal(prevented, false, "Action-bound listener must NEVER call preventDefault()");
    assert.equal(stopped, false, "Action-bound listener must NEVER call stopPropagation()");
    assert.equal(card.classList.contains("ag-ann-completing"), true, "Action-bound click must trigger micro-completion animation");
    assert.equal(card.querySelector(".ag-ann-close").classList.contains("is-complete"), true, "Micro-completion must show emerald check accent");
    env.flushTimers();
    assert.equal(env.doc.getElementById("__ag-annotation-host"), null, "After ~260ms micro-completion, sole action-bound host must unmount");

    // Text input: clicking to focus does NOT resolve prematurely; typing (input event) resolves cleanly!
    vm.runInContext(
      buildAnnotatePageExpr({ clear_existing: true, action: "spotlight", selector: "#audit-note", label: "Add note" }),
      env.ctx,
    );
    const inpCard = env.doc.getElementById("__ag-annotation-host").shadowRoot.querySelector(".ag-ann-card");
    assert.match(inpCard.querySelector(".ag-ann-cue").textContent, /Type to resolve/);
    env.doc.dispatchEvent({ type: "click", target: env.textInput, preventDefault() {}, stopPropagation() {} });
    env.flushTimers();
    assert.ok(env.doc.getElementById("__ag-annotation-host"), "Focusing text input must not dismiss note before typing");
    env.doc.dispatchEvent({ type: "input", target: env.textInput, preventDefault() {}, stopPropagation() {} });
    env.flushTimers();
    assert.equal(env.doc.getElementById("__ag-annotation-host"), null, "Typing into target input must auto-resolve note");

    // Select control: change resolves cleanly
    vm.runInContext(
      buildAnnotatePageExpr({ clear_existing: true, action: "spotlight", selector: "#region-select", label: "Pick region" }),
      env.ctx,
    );
    env.doc.dispatchEvent({ type: "change", target: env.regionSelect, preventDefault() {}, stopPropagation() {} });
    env.flushTimers();
    assert.equal(env.doc.getElementById("__ag-annotation-host"), null, "Changing target select must auto-resolve note");

    // Tour default auto action-advance: clicking step 1 -> step 2 -> final click dissolves cleanly
    vm.runInContext(
      buildAnnotatePageExpr({
        action: "tour",
        steps: [
          { selector: "#btn-deploy", label: "Step 1" },
          { selector: "#btn-pause", label: "Step 2" },
        ],
      }),
      env.ctx,
    );
    assert.deepEqual(JSON.parse(JSON.stringify(vm.runInContext(buildGetAnnotationStateExpr(), env.ctx).activeTour)), { index: 0, total: 2 });
    env.doc.dispatchEvent({ type: "click", target: env.btnA, preventDefault() {}, stopPropagation() {} });
    env.flushTimers();
    assert.deepEqual(JSON.parse(JSON.stringify(vm.runInContext(buildGetAnnotationStateExpr(), env.ctx).activeTour)), { index: 1, total: 2 });
    env.doc.dispatchEvent({ type: "click", target: env.btnB, preventDefault() {}, stopPropagation() {} });
    env.flushTimers();
    assert.equal(env.doc.getElementById("__ag-annotation-host"), null, "Completing final tour step must dissolve host cleanly");
  }

  // 5. Passive Click-Outside Dismissal (NEVER eating clicks) vs manual mode
  {
    const env = createInteractiveSpatialVm();
    vm.runInContext(
      buildAnnotatePageExpr({ clear_existing: true, action: "callout", selector: "#metric-p95", label: "Healthy SLO" }),
      env.ctx,
    );
    const sr = env.doc.getElementById("__ag-annotation-host").shadowRoot;
    const card = sr.querySelector(".ag-ann-card");
    assert.equal(card.getAttribute("data-ann-dismiss"), "click_outside");
    assert.equal(card.querySelector(".ag-ann-cue"), null, "Passive note must not show action-bound cue");

    let prevented = false;
    env.doc.dispatchEvent({ type: "pointerdown", button: 0, target: env.body, preventDefault() { prevented = true; }, stopPropagation() {} });
    assert.equal(prevented, false, "Click-outside dismissal must NEVER swallow user click");
    assert.equal(card.classList.contains("ag-ann-dismissing"), true);
    env.flushTimers();
    assert.equal(env.doc.getElementById("__ag-annotation-host"), null, "Passive note must unmount after click-outside");

    // Manual mode ignores click-outside
    vm.runInContext(
      buildAnnotatePageExpr({ clear_existing: true, action: "callout", selector: "#metric-p95", label: "Pinned", dismiss_on: "manual" }),
      env.ctx,
    );
    env.doc.dispatchEvent({ type: "pointerdown", button: 0, target: env.body, preventDefault() {}, stopPropagation() {} });
    env.flushTimers();
    assert.ok(env.doc.getElementById("__ag-annotation-host"), "Manual annotation must persist on click-outside");
  }

  // 6. Per-Note × Dismiss + Silky 60fps Drag-to-Move + Live Curved Editorial Ink Tether + Scroll Offset Persistence
  {
    const env = createInteractiveSpatialVm();
    vm.runInContext(
      buildAnnotatePageExpr({
        clear_existing: true,
        items: [
          { id: "n1", action: "spotlight", selector: "#btn-deploy", label: "Deploy", dismiss_on: "manual" },
          { id: "n2", action: "callout", selector: "#metric-p95", label: "SLO", dismiss_on: "manual" },
        ],
      }),
      env.ctx,
    );
    const sr = env.doc.getElementById("__ag-annotation-host").shadowRoot;
    const card1 = sr.querySelectorAll(".ag-ann-card").find((c) => c.getAttribute("data-ann-id") === "n1");
    const initLeft = parseFloat(card1.style.left);
    const initTop = parseFloat(card1.style.top);

    // Drag card1 +260px right, +110px down -> live Editorial Ink tether renders immediately!
    card1.dispatchEvent({ type: "pointerdown", button: 0, target: card1, clientX: initLeft + 20, clientY: initTop + 15 });
    env.ctx.dispatchEvent({ type: "pointermove", clientX: initLeft + 280, clientY: initTop + 125, preventDefault() {} });
    assert.equal(card1.classList.contains("is-dragging"), true, "Card must lift with .is-dragging while dragging");
    const draggedLeft = parseFloat(card1.style.left);
    const draggedTop = parseFloat(card1.style.top);
    assert.ok(draggedLeft > initLeft + 200, "Dragging card must update style.left smoothly");
    assert.ok(draggedTop > initTop + 80, "Dragging card must update style.top smoothly");
    const tetherG = sr.querySelector(".ag-ann-tether");
    assert.ok(tetherG, "Dragging note away from target must render live curved Editorial Ink tether");
    assert.ok(tetherG.querySelectorAll("path").length >= 3, "Tether must draw dual-pass Bezier filament + organic halo ring");
    env.ctx.dispatchEvent({ type: "pointerup", clientX: initLeft + 280, clientY: initTop + 125 });
    assert.equal(card1.classList.contains("is-dragging"), false);

    // Scroll reproject preserves relative drag offset & tether!
    env.btnA._rect = { left: 100, top: 172, width: 140, height: 38, right: 240, bottom: 210 };
    env.ctx.dispatchEvent({ type: "scroll" });
    const reprojectedCard1 = sr.querySelectorAll(".ag-ann-card").find((c) => c.getAttribute("data-ann-id") === "n1");
    assert.ok(
      Math.abs(parseFloat(reprojectedCard1.style.top) - (draggedTop + 100)) <= 2,
      "Persisted relative drag offset must track target cleanly across scroll/reproject",
    );
    assert.ok(sr.querySelector(".ag-ann-tether"), "Live Editorial Ink tether must persist across scroll/reproject");

    // Click per-note × on n2 -> removes ONLY n2, preserving dragged n1
    const card2 = sr.querySelectorAll(".ag-ann-card").find((c) => c.getAttribute("data-ann-id") === "n2");
    card2.querySelector(".ag-ann-close").dispatchEvent({ type: "click" });
    env.flushTimers();
    const afterClose2 = vm.runInContext(buildGetAnnotationStateExpr(), env.ctx);
    assert.deepEqual(JSON.parse(JSON.stringify(afterClose2.ids)), ["n1"], "Clicking × on n2 must remove only n2");

    // Click per-note × on final remaining note n1 -> tears down entire host!
    const lastCard1 = sr.querySelectorAll(".ag-ann-card").find((c) => c.getAttribute("data-ann-id") === "n1");
    lastCard1.querySelector(".ag-ann-close").dispatchEvent({ type: "click" });
    env.flushTimers();
    assert.equal(env.doc.getElementById("__ag-annotation-host"), null, "Dismissing last note via × must unmount host cleanly");
  }
});

test("v11 Selection Popup & Cross-System Spatial Sync: Singleton Takeover, Click-Outside in All Modes, Drag-to-Move Persistence, Selectionchange Guard & Annotation Yield Coordination", async () => {
  const popupScriptSrc = fs.readFileSync(new URL("../extension/selection-popup.js", import.meta.url), "utf8");

  // Static invariant checks on selection-popup.js
  assert.doesNotMatch(popupScriptSrc, /font-weight:\s*(?:480|520|550|560|620)\b/, "selection-popup.js must have ZERO snap-to-bold font weights");
  assert.doesNotMatch(popupScriptSrc, /\bborder:\s*[1-9]\d*(?:\.\d+)?px\s+solid/i, "selection-popup.js must have ZERO solid borders");
  assert.doesNotMatch(popupScriptSrc, /0\s+0\s+0\s+(?:0?\.[1-9]|[1-9](?:\.\d+)?)px/, "selection-popup.js must have ZERO outline rings");

  const docListeners = new Map();
  const winListeners = new Map();
  let currentSelText = "";
  let currentRangeRect = { left: 160, top: 260, right: 420, bottom: 282, width: 260, height: 22 };
  let mockPort = null;

  const makeNode = (tag, ns = null) => {
    const cls = new Set();
    const attrs = new Map();
    const listeners = new Map();
    let ownText = "";
    const el = {
      nodeType: 1,
      namespaceURI: ns,
      tagName: String(tag || "div").toUpperCase(),
      id: "",
      parentElement: null,
      parentNode: null,
      children: [],
      childNodes: [],
      style: { cssText: "", left: "", top: "", display: "", pointerEvents: "", marginRight: "", background: "", color: "" },
      shadowRoot: null,
      value: "",
      disabled: false,
      isConnected: true,
      scrollHeight: 120,
      scrollTop: 0,
      clientHeight: 120,
      _rect: { left: 160, top: 260, width: 260, height: 60, right: 420, bottom: 320 },
      get firstChild() { return this.children[0] || null; },
      get className() { return [...cls].join(" "); },
      set className(v) { cls.clear(); String(v || "").split(/\s+/).filter(Boolean).forEach((c) => cls.add(c)); },
      classList: {
        add: (...c) => c.forEach((k) => cls.add(k)),
        remove: (...c) => c.forEach((k) => cls.delete(k)),
        delete: (k) => cls.delete(k),
        contains: (k) => cls.has(k),
      },
      get textContent() { return ownText + this.children.map((c) => c.textContent || "").join(""); },
      set textContent(v) { ownText = String(v ?? ""); this.children = []; this.childNodes = []; },
      set innerHTML(_v) { throw new Error("TrustedHTML violation"); },
      setAttribute(k, v) {
        const s = String(v);
        attrs.set(k, s);
        if (k === "id") el.id = s;
        if (k === "class") el.className = s;
      },
      getAttribute: (k) => (k === "id" ? el.id || null : attrs.get(k) ?? null),
      hasAttribute: (k) => attrs.has(k) || (k === "id" && Boolean(el.id)),
      removeAttribute: (k) => attrs.delete(k),
      appendChild(c) {
        if (c && typeof c === "object") {
          c.parentElement = el;
          c.parentNode = el;
          c.isConnected = true;
          el.children.push(c);
          el.childNodes.push(c);
        }
        return c;
      },
      removeChild(c) {
        el.children = el.children.filter((x) => x !== c);
        el.childNodes = el.childNodes.filter((x) => x !== c);
        if (c) { c.parentElement = null; c.parentNode = null; c.isConnected = false; }
        return c;
      },
      remove() {
        el.isConnected = false;
        if (el.parentElement) el.parentElement.removeChild(el);
      },
      contains(target) {
        let cur = target;
        while (cur) { if (cur === el) return true; cur = cur.parentElement; }
        return false;
      },
      getRootNode() {
        let cur = el;
        while (cur.parentElement) cur = cur.parentElement;
        return cur;
      },
      attachShadow() {
        const sr = makeNode("shadow-root");
        sr.nodeType = 11;
        sr.host = el;
        sr.activeElement = null;
        el.shadowRoot = sr;
        return sr;
      },
      addEventListener(ev, fn) {
        if (!listeners.has(ev)) listeners.set(ev, new Set());
        listeners.get(ev).add(fn);
      },
      removeEventListener(ev, fn) {
        listeners.get(ev)?.delete(fn);
      },
      dispatch(ev, payload = {}) {
        const obj = { type: ev, target: el, preventDefault() {}, stopPropagation() {}, ...payload };
        for (const fn of [...(listeners.get(ev) || [])]) fn(obj);
      },
      focus() {},
      blur() {},
      getBoundingClientRect() {
        if (cls.has("ag-sp-card")) {
          const left = parseFloat(el.style.left) || 0;
          const top = parseFloat(el.style.top) || 0;
          const w = el.getAttribute("data-mode") === "input" ? 300 : 368;
          const h = el.getAttribute("data-mode") === "input" ? 38 : 190;
          return { left, top, right: left + w, bottom: top + h, width: w, height: h };
        }
        if (cls.has("ag-ann-card")) {
          const left = parseFloat(el.style.left) || 0;
          const top = parseFloat(el.style.top) || 0;
          return { left, top, right: left + 210, bottom: top + 68, width: 210, height: 68 };
        }
        return { ...el._rect };
      },
      closest(sel) {
        let cur = el;
        while (cur) { if (cur.matches?.(sel)) return cur; cur = cur.parentElement; }
        return null;
      },
      matches(sel) {
        for (const part of String(sel).split(",").map((s) => s.trim())) {
          if (!part) continue;
          if (part.startsWith("#") && el.id === part.slice(1)) return true;
          if (part.startsWith(".") && part.slice(1).split(".").every((t) => cls.has(t))) return true;
          const attrM = /^\[([^=\]]+)(?:="([^"]*)")?\]$/.exec(part);
          if (attrM) {
            const val = el.getAttribute(attrM[1]);
            if (attrM[2] === undefined ? val !== null : val === attrM[2]) return true;
          }
          if (el.tagName.toLowerCase() === part.toLowerCase()) return true;
        }
        return false;
      },
      querySelector(sel) { return el.querySelectorAll(sel)[0] ?? null; },
      querySelectorAll(sel) {
        const out = [];
        const walk = (root) => {
          for (const c of root.children || []) {
            if (c.matches?.(sel)) out.push(c);
            walk(c);
          }
        };
        walk(el);
        return out;
      },
    };
    return el;
  };

  const docRoot = makeNode("html");
  const body = makeNode("body");
  docRoot.appendChild(body);
  const articleP = makeNode("p");
  articleP.setAttribute("id", "article-p");
  articleP.textContent = "Tail latency exceeds 45ms across two consecutive windows.";
  articleP._rect = { left: 160, top: 260, width: 420, height: 48, right: 580, bottom: 308 };
  body.appendChild(articleP);

  // Inject TWO stale orphaned hosts to prove strict singleton sweep on boot!
  const orphan1 = makeNode("div");
  orphan1.setAttribute("id", "__ag-selection-popup-host");
  const orphan2 = makeNode("div");
  orphan2.setAttribute("id", "__ag-selection-popup-host");
  docRoot.appendChild(orphan1);
  docRoot.appendChild(orphan2);

  const doc = {
    nodeType: 9,
    title: "Spatial Sync Spec",
    documentElement: docRoot,
    body,
    activeElement: articleP,
    createElement: (t) => makeNode(t),
    createElementNS: (ns, t) => makeNode(t, ns),
    createTextNode: (txt) => ({ nodeType: 3, textContent: String(txt), parentElement: articleP }),
    getElementById: (id) => docRoot.querySelector(`#${id}`),
    querySelector: (sel) => docRoot.querySelector(sel),
    querySelectorAll: (sel) => docRoot.querySelectorAll(sel),
    elementFromPoint: () => body,
    addEventListener: (ev, fn) => {
      if (!docListeners.has(ev)) docListeners.set(ev, new Set());
      docListeners.get(ev).add(fn);
    },
    removeEventListener: (ev, fn) => {
      docListeners.get(ev)?.delete(fn);
    },
    dispatchEvent: (ev) => {
      const obj = typeof ev === "string" ? { type: ev, target: body } : ev;
      for (const fn of [...(docListeners.get(obj.type) || [])]) fn(obj);
      return true;
    },
  };
  articleP.ownerDocument = doc;

  const makePopupVm = () => {
    const ctx = vm.createContext({
      window: null,
      document: doc,
      location: { href: "https://docs.example.test/spatial" },
      innerWidth: 1200,
      innerHeight: 800,
      scrollX: 0,
      scrollY: 0,
      setTimeout,
      clearTimeout,
      requestAnimationFrame: (fn) => { fn(16); return 1; },
      cancelAnimationFrame: () => {},
      Math, String, Number, Boolean, Array, Object, Map, Set, Promise, RegExp, JSON, Date,
      Event: class Event { constructor(type) { this.type = type; } },
      CustomEvent: class CustomEvent { constructor(type, opts = {}) { this.type = type; this.detail = opts.detail; } },
      PointerEvent: function PointerEvent() {},
      MutationObserver: class MutationObserver { observe() {} disconnect() {} },
      getComputedStyle: () => ({ display: "block", visibility: "visible", opacity: "1", position: "static", backgroundColor: "rgb(255, 255, 255)" }),
      matchMedia: () => ({ matches: false }),
      CSS: { escape: (s) => s },
      Node: { ELEMENT_NODE: 1 },
      crypto: { randomUUID: () => "sp-uuid-1" },
      navigator: { clipboard: { writeText: async () => {} } },
      chrome: {
        runtime: {
          id: "ag-ext-v1",
          onMessage: { addListener() {}, removeListener() {} },
          sendMessage: async (msg) => {
            if (msg?.type === "selection:getConfig") return { ok: true, enabled: true, policy: "allow", theme: "light", tabId: 5 };
            return { ok: true };
          },
          connect: () => {
            const handlers = [];
            mockPort = {
              postMessage(req) {
                handlers.forEach((fn) =>
                  fn({ type: "done", requestId: req.requestId, sessionId: "inline-s1", fullText: "Answer prose **verified**." }),
                );
              },
              onMessage: { addListener: (fn) => handlers.push(fn) },
              onDisconnect: { addListener() {} },
              disconnect() {},
            };
            return mockPort;
          },
        },
      },
    });
    ctx.window = ctx;
    ctx.addEventListener = (ev, fn) => {
      if (!winListeners.has(ev)) winListeners.set(ev, new Set());
      winListeners.get(ev).add(fn);
    };
    ctx.removeEventListener = (ev, fn) => {
      winListeners.get(ev)?.delete(fn);
    };
    ctx.dispatchEvent = (ev) => {
      for (const fn of [...(winListeners.get(ev.type) || [])]) fn(ev);
      return true;
    };
    ctx.getSelection = () => ({
      rangeCount: currentSelText ? 1 : 0,
      isCollapsed: !currentSelText,
      anchorNode: articleP,
      focusNode: articleP,
      toString: () => currentSelText,
      getRangeAt: () => ({ startOffset: 0, endOffset: currentSelText.length, getBoundingClientRect: () => currentRangeRect }),
    });
    return ctx;
  };

  // Boot instance 1 -> sweeps both stale orphan hosts
  const vm1 = makePopupVm();
  vm.runInContext(popupScriptSrc, vm1, { filename: "extension/selection-popup.js" });
  assert.equal(doc.querySelectorAll("#__ag-selection-popup-host").length, 0, "Orphan hosts must be swept on boot");

  // Simulate extension reload creating a NEW isolated world (vm2) -> triggers singleton takeover & tears down vm1!
  const vm2 = makePopupVm();
  vm.runInContext(popupScriptSrc, vm2, { filename: "extension/selection-popup.js" });
  assert.equal(vm1.__agSelectionPopupInstalled, false, "Older extension-reload instance must tear itself down on singleton takeover");
  assert.equal(vm2.__agSelectionPopupInstalled, true);

  // Mount passive annotation right below #article-p, then open selection-popup -> passive note must yield cleanly!
  vm.runInContext(
    buildAnnotatePageExpr({ clear_existing: true, action: "callout", selector: "#article-p", label: "Passive Note" }),
    vm2,
  );
  assert.equal(doc.querySelectorAll("#__ag-annotation-host").length, 1);

  currentSelText = "Tail latency exceeds 45ms";
  doc.dispatchEvent({ type: "pointerup", target: articleP, clientX: 280, clientY: 270 });
  await new Promise((r) => setTimeout(r, 45));

  assert.equal(doc.querySelectorAll("#__ag-selection-popup-host").length, 1, "Strictly 1 #__ag-selection-popup-host mounted");
  const spHost = doc.getElementById("__ag-selection-popup-host");
  const card = spHost.shadowRoot.querySelector(".ag-sp-card");
  assert.equal(card.getAttribute("data-mode"), "input");
  assert.ok(docRoot.getAttribute("data-ag-sp-rect"), "Visible selection popup must publish data-ag-sp-rect for cross-system spatial sync");

  // Submit question -> transitions to answer mode
  const inp = spHost.shadowRoot.querySelector(".ag-sp-input");
  inp.value = "Why two windows?";
  spHost.shadowRoot.querySelector(".ag-sp-send-btn").dispatch("click");
  await new Promise((r) => setTimeout(r, 20));
  assert.equal(card.getAttribute("data-mode"), "answer");

  // Trailing selectionchange MUST NOT clobber the open expanded answer card back to compact pill!
  doc.dispatchEvent({ type: "selectionchange" });
  await new Promise((r) => setTimeout(r, 175));
  assert.equal(card.getAttribute("data-mode"), "answer", "Trailing selectionchange must NOT clobber an open answer card");

  // Drag expanded answer card by its header -> moves smoothly & persists dragged position across resize!
  const header = spHost.shadowRoot.querySelector(".ag-sp-header");
  const beforeLeft = parseFloat(card.style.left);
  const beforeTop = parseFloat(card.style.top);
  card.dispatch("pointerdown", { button: 0, target: header, clientX: beforeLeft + 50, clientY: beforeTop + 14 });
  vm2.dispatchEvent({ type: "pointermove", clientX: beforeLeft + 210, clientY: beforeTop - 80, preventDefault() {} });
  assert.equal(card.classList.contains("is-dragging"), true);
  vm2.dispatchEvent({ type: "pointerup", clientX: beforeLeft + 210, clientY: beforeTop - 80 });
  assert.equal(card.classList.contains("is-dragging"), false);
  const afterLeft = parseFloat(card.style.left);
  const afterTop = parseFloat(card.style.top);
  assert.ok(afterLeft > beforeLeft + 100, "Dragging selection-popup header must move card horizontally");
  assert.ok(afterTop < beforeTop - 40, "Dragging selection-popup header must move card vertically");

  // Resize preserves dragged position
  vm2.dispatchEvent({ type: "resize" });
  assert.equal(parseFloat(card.style.left), afterLeft, "Resize must preserve user-dragged position");

  // Clicking outside while in answer mode cleanly closes card WITHOUT swallowing user click!
  let outsidePrevented = false;
  let outsideStopped = false;
  doc.dispatchEvent({
    type: "pointerdown",
    button: 0,
    target: body,
    clientX: 40,
    clientY: 40,
    preventDefault() { outsidePrevented = true; },
    stopPropagation() { outsideStopped = true; },
  });
  assert.equal(outsidePrevented, false, "Click-outside dismissal in selection-popup must NEVER call preventDefault()");
  assert.equal(outsideStopped, false, "Click-outside dismissal in selection-popup must NEVER call stopPropagation()");
  assert.equal(card.getAttribute("data-mode"), "hidden", "Clicking outside in answer mode must dismiss the popup cleanly");
  assert.equal(docRoot.getAttribute("data-ag-sp-rect"), null, "Hidden selection popup must clear data-ag-sp-rect");
});

test("v11 Phase 2 Dual-World Parity: extension/background.js Ephemeral Spatial Engine, Tour Item-Clearing Fix, #291 Micro-Polishes & browser_annotate dismiss_on", () => {
  const bgSrc = fs.readFileSync(path.join(process.cwd(), "extension", "background.js"), "utf8");
  const axSrc = fs.readFileSync(path.join(process.cwd(), "src", "browser-ax.mjs"), "utf8");
  const srvSrc = fs.readFileSync(path.join(process.cwd(), "src", "server.mjs"), "utf8");
  const spSrc = fs.readFileSync(path.join(process.cwd(), "extension", "selection-popup.js"), "utf8");

  const startIdx = bgSrc.indexOf("function clearPageAnnotationsInTab(targetId)");
  const endIdx = bgSrc.indexOf("async function resolveTargetTabForAnnotation(tabId)");
  assert.ok(startIdx > 0 && endIdx > startIdx, "Must locate annotation engine block in extension/background.js");
  const bgAnnBlock = bgSrc.slice(startIdx, endIdx);
  const axAnnBlock = axSrc.slice(axSrc.indexOf("export function buildAnnotatePageExpr"));

  // 1. Dual-world parity & strict security/visual invariant audit
  for (const [label, code] of [
    ["src/browser-ax.mjs (annotations)", axAnnBlock],
    ["extension/background.js (annotations)", bgAnnBlock],
    ["extension/selection-popup.js", spSrc],
  ]) {
    assert.doesNotMatch(code, /\.(innerHTML|outerHTML)\b|insertAdjacentHTML|\beval\s*\(|new\s+Function\b/, `${label} must have zero unsafe HTML/eval sinks`);
    assert.doesNotMatch(code, /border\s*:\s*[1-9](?:\.\d+)?px\s+solid/i, `${label} must have zero border: 1px+ solid CSS`);
    assert.doesNotMatch(code, /0\s+0\s+0\s+[1-9](?:\.\d+)?px/i, `${label} must have zero 0 0 0 Npx ring shadows`);
    assert.doesNotMatch(code, /inset\s+0\s+1px\s+0/i, `${label} must have zero inset 0 1px 0 hairlines`);
    assert.doesNotMatch(code, /font-weight\s*:\s*(480|520|550|560|620)\b/i, `${label} must avoid snap-to-bold font weights`);
  }
  for (const [label, code] of [
    ["src/browser-ax.mjs", axAnnBlock],
    ["extension/background.js", bgAnnBlock],
  ]) {
    assert.match(code, /\.ag-ann-close[\s\S]*?width:\s*24px;[\s\S]*?height:\s*24px;/i, `${label} must provide 24x24 .ag-ann-close hit target`);
    assert.match(code, /siblingTextStrips/, `${label} must implement multi-line text-strip clearance`);
    assert.match(code, /hasAdjacentControls/, `${label} must implement sibling control-row clearance`);
    assert.match(code, /ag-ann-tether/, `${label} must render curved Editorial Ink drag tethers`);
    assert.match(code, /data-ag-ann-host/, `${label} must tag hosts for strict singleton sweeping`);
    assert.match(code, /data-ag-sp-rect/, `${label} must coordinate with selection-popup rect`);
  }

  // 2. browser_annotate schema + normalizeAnnotateSpec dismiss_on contract in src/server.mjs
  assert.match(srvSrc, /SUPPORTED_ANNOTATE_DISMISS_MODES/, "src/server.mjs must define SUPPORTED_ANNOTATE_DISMISS_MODES");
  const normStart = srvSrc.indexOf("const SUPPORTED_ANNOTATE_ACTIONS");
  const normEnd = srvSrc.indexOf("function formatCanonicalTabId");
  assert.ok(normStart > 0 && normEnd > normStart);
  const normCtx = vm.createContext({ Set, Map, Number, String, Boolean, Array, Object, TypeError, Math, RegExp });
  vm.runInContext(
    `function normalizeElementTarget(v) { return v == null ? undefined : Number(v); }\n${srvSrc.slice(normStart, normEnd)}\nthis.normalizeAnnotateSpec = normalizeAnnotateSpec;`,
    normCtx,
  );
  const normSingle = normCtx.normalizeAnnotateSpec({ action: "callout", selector: "#p", label: "Note", dismissOn: "click-outside" });
  assert.equal(normSingle.dismiss_on, "click_outside");
  const normBatch = normCtx.normalizeAnnotateSpec({
    dismiss_on: "manual",
    items: [{ action: "spotlight", selector: "#btn", dismiss_on: "action" }],
  });
  assert.equal(normBatch.dismiss_on, "manual");
  assert.equal(normBatch.items[0].dismiss_on, "action");
  const normTour = normCtx.normalizeAnnotateSpec({
    action: "tour",
    dismiss_on: "auto",
    steps: [{ selector: "#a", dismissOn: "outside" }],
  });
  assert.equal(normTour.dismiss_on, "auto");
  assert.equal(normTour.steps[0].dismiss_on, "click_outside");
  assert.throws(
    () => normCtx.normalizeAnnotateSpec({ action: "spotlight", selector: "#btn", dismiss_on: "invalid_mode" }),
    /Unsupported browser_annotate dismiss_on/,
  );

  // 3. Execute extension/background.js runPageAnnotationEngineInTab & clearPageAnnotationsInTab in isolated VM
  const createIsolatedBgVm = () => {
    const docListeners = new Map();
    const winListeners = new Map();
    const pendingTimers = new Map();
    const runtimeMessages = [];
    let timerSeq = 1;

    const flushTimers = () => {
      let guard = 0;
      while (pendingTimers.size > 0 && guard++ < 32) {
        const entries = [...pendingTimers.entries()];
        pendingTimers.clear();
        for (const [, fn] of entries) fn();
      }
    };

    const makeNode = (tag, ns = null, rect = null) => {
      const attrs = new Map();
      const cls = new Set();
      const listeners = new Map();
      const children = [];
      let textContentVal = "";
      let styleCss = "";
      const styleObj = {
        get cssText() { return styleCss; },
        set cssText(v) { styleCss = String(v || ""); },
        display: "",
        left: "",
        top: "",
        background: "",
        color: "",
        marginRight: "",
        animationDelay: "",
        animationDuration: "",
      };
      const node = {
        nodeType: 1,
        namespaceURI: ns,
        tagName: String(tag).toUpperCase(),
        parentElement: null,
        parentNode: null,
        children,
        get childNodes() { return children; },
        get firstChild() { return children[0] || null; },
        style: styleObj,
        shadowRoot: null,
        _rect: rect || { left: 100, top: 120, width: 120, height: 34, right: 220, bottom: 154 },
        _computedStyle: null,
        get id() { return attrs.get("id") || ""; },
        set id(v) { attrs.set("id", String(v)); },
        get className() { return [...cls].join(" "); },
        set className(v) {
          cls.clear();
          for (const c of String(v || "").split(/\s+/).filter(Boolean)) cls.add(c);
          attrs.set("class", [...cls].join(" "));
        },
        classList: {
          add: (...names) => { names.forEach((n) => cls.add(n)); attrs.set("class", [...cls].join(" ")); },
          remove: (...names) => { names.forEach((n) => cls.delete(n)); attrs.set("class", [...cls].join(" ")); },
          contains: (n) => cls.has(n),
        },
        get textContent() {
          if (textContentVal) return textContentVal;
          return children.map((c) => c.textContent || "").join("");
        },
        set textContent(v) { textContentVal = String(v ?? ""); },
        get isConnected() {
          let cur = node;
          while (cur) {
            if (cur === docRoot) return true;
            cur = cur.parentElement || cur._shadowHost || null;
          }
          return false;
        },
        setAttribute(k, v) {
          attrs.set(String(k), String(v));
          if (k === "class") node.className = v;
        },
        getAttribute: (k) => (attrs.has(String(k)) ? attrs.get(String(k)) : null),
        hasAttribute: (k) => attrs.has(String(k)),
        removeAttribute: (k) => attrs.delete(String(k)),
        appendChild(ch) {
          if (!ch) return ch;
          if (ch.parentElement && ch.parentElement !== node) ch.remove?.();
          ch.parentElement = node;
          ch.parentNode = node;
          children.push(ch);
          return ch;
        },
        removeChild(ch) {
          const i = children.indexOf(ch);
          if (i >= 0) {
            children.splice(i, 1);
            ch.parentElement = null;
            ch.parentNode = null;
          }
          return ch;
        },
        remove() {
          if (node.parentElement) node.parentElement.removeChild(node);
        },
        contains(other) {
          let cur = other;
          while (cur) {
            if (cur === node) return true;
            cur = cur.parentElement;
          }
          return false;
        },
        getRootNode() {
          let cur = node;
          while (cur.parentElement) cur = cur.parentElement;
          return cur;
        },
        attachShadow() {
          const sr = makeNode("#shadow-root");
          sr._shadowHost = node;
          node.shadowRoot = sr;
          return sr;
        },
        addEventListener(type, fn) {
          if (!listeners.has(type)) listeners.set(type, new Set());
          listeners.get(type).add(fn);
        },
        removeEventListener(type, fn) {
          listeners.get(type)?.delete(fn);
        },
        dispatch(type, extra = {}) {
          const ev = { type, target: node, button: 0, preventDefault() {}, stopPropagation() {}, ...extra };
          for (const fn of [...(listeners.get(type) || [])]) fn(ev);
          return ev;
        },
        getBoundingClientRect() {
          if (cls.has("ag-ann-card")) {
            const l = parseFloat(styleObj.left) || 0;
            const t = parseFloat(styleObj.top) || 0;
            const w = cls.has("ag-ann-micro") ? 136 : 210;
            const h = cls.has("ag-ann-micro") ? 28 : 60;
            return { left: l, top: t, width: w, height: h, right: l + w, bottom: t + h };
          }
          return { ...node._rect };
        },
        scrollIntoView() {},
        matches(sel) {
          for (const rawPart of String(sel).split(",")) {
            const part = rawPart.trim();
            if (!part) continue;
            if (part.includes(":not(")) {
              const baseTag = part.split(":")[0].trim().toLowerCase();
              if (baseTag && node.tagName.toLowerCase() === baseTag && attrs.get("type") !== "hidden") return true;
              continue;
            }
            if (part.startsWith("#") && node.id === part.slice(1)) return true;
            if (part.startsWith(".") && cls.has(part.slice(1))) return true;
            const attrM = /^\[([^=\]]+)(?:="([^"]*)")?\]$/.exec(part);
            if (attrM) {
              if (attrM[2] === undefined ? attrs.has(attrM[1]) : attrs.get(attrM[1]) === attrM[2]) return true;
            }
            if (node.tagName.toLowerCase() === part.toLowerCase()) return true;
          }
          return false;
        },
        closest(sel) {
          let cur = node;
          while (cur && cur.nodeType === 1) {
            if (cur.matches(sel)) return cur;
            cur = cur.parentElement;
          }
          return null;
        },
        querySelector(sel) { return node.querySelectorAll(sel)[0] || null; },
        querySelectorAll(sel) {
          const out = [];
          const walk = (root) => {
            for (const c of root.children || []) {
              if (c.matches?.(sel)) out.push(c);
              walk(c);
            }
          };
          walk(node);
          return out;
        },
      };
      return node;
    };

    const docRoot = makeNode("html", null, { left: 0, top: 0, width: 1200, height: 760, right: 1200, bottom: 760 });
    const body = makeNode("body", null, { left: 0, top: 0, width: 1200, height: 760, right: 1200, bottom: 760 });
    docRoot.appendChild(body);

    const btnDeploy = makeNode("button", null, { left: 100, top: 220, width: 120, height: 34, right: 220, bottom: 254 });
    btnDeploy.setAttribute("id", "btn-deploy");
    btnDeploy.textContent = "Deploy 25%";
    const btnPause = makeNode("button", null, { left: 234, top: 220, width: 110, height: 34, right: 344, bottom: 254 });
    btnPause.setAttribute("id", "btn-pause");
    btnPause.textContent = "Pause";
    const textFilter = makeNode("input", null, { left: 358, top: 220, width: 180, height: 34, right: 538, bottom: 254 });
    textFilter.setAttribute("id", "text-filter");
    textFilter.setAttribute("type", "text");

    // Two-line enclosing paragraph with inline highlighted phrase on line 1 (top 400..420 inside 398..452 <p>)
    const multiLineP = makeNode("p", null, { left: 100, top: 398, width: 520, height: 54, right: 620, bottom: 452 });
    multiLineP.setAttribute("id", "multi-line-p");
    multiLineP.textContent = "Line one contains the auto-halt rule that wraps onto line two descenders.";
    const inlinePhrase = makeNode("span", null, { left: 240, top: 400, width: 150, height: 20, right: 390, bottom: 420 });
    inlinePhrase.setAttribute("id", "inline-phrase");
    inlinePhrase.textContent = "auto-halt rule";
    multiLineP.appendChild(inlinePhrase);

    body.appendChild(btnDeploy);
    body.appendChild(btnPause);
    body.appendChild(textFilter);
    body.appendChild(multiLineP);

    const doc = {
      nodeType: 9,
      documentElement: docRoot,
      body,
      activeElement: body,
      createElement: (t) => makeNode(t),
      createElementNS: (ns, t) => makeNode(t, ns),
      getElementById: (id) => docRoot.querySelector(`#${id}`),
      querySelector: (s) => docRoot.querySelector(s),
      querySelectorAll: (s) => docRoot.querySelectorAll(s),
      addEventListener: (t, fn) => {
        if (!docListeners.has(t)) docListeners.set(t, new Set());
        docListeners.get(t).add(fn);
      },
      removeEventListener: (t, fn) => docListeners.get(t)?.delete(fn),
      dispatchEvent: (ev) => {
        const obj = typeof ev === "string" ? { type: ev, target: body } : ev;
        for (const fn of [...(docListeners.get(obj.type) || [])]) fn(obj);
        return true;
      },
    };

    const ctx = vm.createContext({
      window: null,
      document: doc,
      chrome: {
        runtime: {
          sendMessage: (m) => {
            runtimeMessages.push(m);
            return Promise.resolve({ ok: true });
          },
        },
      },
      innerWidth: 1200,
      innerHeight: 760,
      scrollX: 0,
      scrollY: 0,
      performance: { now: () => 1000 },
      Event: class Event { constructor(type) { this.type = type; } },
      CustomEvent: class CustomEvent { constructor(type, opts = {}) { this.type = type; this.detail = opts.detail; } },
      PointerEvent: function PointerEvent() {},
      getComputedStyle: () => ({ display: "block", visibility: "visible", opacity: "1", position: "static", backgroundColor: "rgb(250, 249, 245)" }),
      matchMedia: () => ({ matches: false }),
      MutationObserver: class MutationObserver { observe() {} disconnect() {} },
      requestAnimationFrame: (fn) => { fn(1016); return 1; },
      cancelAnimationFrame: () => {},
      setTimeout: (fn) => {
        const id = timerSeq++;
        pendingTimers.set(id, fn);
        return id;
      },
      clearTimeout: (id) => pendingTimers.delete(id),
      addEventListener: (t, fn) => {
        if (!winListeners.has(t)) winListeners.set(t, new Set());
        winListeners.get(t).add(fn);
      },
      removeEventListener: (t, fn) => winListeners.get(t)?.delete(fn),
      dispatchEvent: (ev) => {
        for (const fn of [...(winListeners.get(ev.type) || [])]) fn(ev);
        return true;
      },
      CSS: { escape: (s) => s },
      Node: { ELEMENT_NODE: 1 },
    });
    ctx.window = ctx;
    doc.defaultView = ctx;
    vm.runInContext(`${bgAnnBlock}\nthis.clearPageAnnotationsInTab = clearPageAnnotationsInTab;\nthis.runPageAnnotationEngineInTab = runPageAnnotationEngineInTab;`, ctx);
    return { ctx, doc, docRoot, body, btnDeploy, btnPause, textFilter, multiLineP, inlinePhrase, flushTimers, makeNode, runtimeMessages };
  };

  // 3a. Strict singleton sweep, dedup, sibling control avoidance & multi-line text-strip clearance
  {
    const env = createIsolatedBgVm();
    const staleA = env.makeNode("div");
    staleA.setAttribute("id", "__ag-annotation-host");
    const staleB = env.makeNode("div");
    staleB.setAttribute("id", "__ag-annotation-host");
    env.docRoot.appendChild(staleA);
    env.docRoot.appendChild(staleB);

    const r1 = env.ctx.runPageAnnotationEngineInTab({
      action: "spotlight",
      selector: "#btn-deploy",
      label: "Deploy Canary",
      detail: "Click to resolve",
    });
    assert.equal(r1.ok, true);
    assert.equal(r1.count, 1);
    assert.equal(env.doc.querySelectorAll("#__ag-annotation-host").length, 1, "background.js must sweep duplicate hosts");

    // Verify #291 sibling control avoidance: card must NOT overlap sibling #btn-pause or #text-filter!
    const sr = env.doc.getElementById("__ag-annotation-host").shadowRoot;
    const card = sr.querySelector(".ag-ann-card");
    const cRect = card.getBoundingClientRect();
    const overlap = (a, b) =>
      Math.max(0, Math.min(a.right, b.right) - Math.max(a.left, b.left)) *
      Math.max(0, Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top));
    assert.equal(overlap(cRect, env.btnPause.getBoundingClientRect()), 0, "Card must not cover sibling button #btn-pause");
    assert.equal(overlap(cRect, env.textFilter.getBoundingClientRect()), 0, "Card must not cover sibling input #text-filter");
    assert.equal(sr.querySelector(".ag-ann-whisper").style.display, "none", "Single card annotation must hide redundant whisper bar");

    // Repeated callout on same element deduplicates in-place instead of creating 2 notes
    const r2 = env.ctx.runPageAnnotationEngineInTab({
      action: "callout",
      selector: "#btn-deploy",
      label: "Updated Deploy",
    });
    assert.equal(r2.count, 1, "background.js must deduplicate note-bearing callout on same element");
    assert.equal(sr.querySelectorAll(".ag-ann-card").length, 1);

    // Multi-line enclosing paragraph clearance (#291): note for inline line-1 phrase must clear line-2 bottom (452px)
    const rLine = env.ctx.runPageAnnotationEngineInTab({
      clear_existing: true,
      action: "underline",
      selector: "#inline-phrase",
      label: "Auto-Halt Rule",
    });
    assert.equal(rLine.count, 1);
    const lineCardRect = sr.querySelector(".ag-ann-card").getBoundingClientRect();
    assert.ok(
      lineCardRect.top >= 458 || lineCardRect.bottom <= 394,
      `Inline phrase card (top=${lineCardRect.top}, bottom=${lineCardRect.bottom}) must clear enclosing 2-line <p> (398..452)`,
    );

    // Drag card -> live curved Editorial Ink tether renders & persists across resize
    const startL = parseFloat(card.style.left) || lineCardRect.left;
    const startT = parseFloat(card.style.top) || lineCardRect.top;
    const lineCard = sr.querySelector(".ag-ann-card");
    lineCard.dispatch("pointerdown", { button: 0, target: lineCard, clientX: startL + 30, clientY: startT + 15 });
    env.ctx.dispatchEvent({ type: "pointermove", clientX: startL + 220, clientY: startT + 90, preventDefault() {} });
    assert.ok(sr.querySelectorAll(".ag-ann-tether").length === 1, "background.js drag must render live Editorial Ink tether");
    env.ctx.dispatchEvent({ type: "pointerup", clientX: startL + 220, clientY: startT + 90 });
    const draggedLeft = parseFloat(lineCard.style.left);
    env.ctx.dispatchEvent({ type: "resize" });
    assert.equal(parseFloat(sr.querySelector(".ag-ann-card").style.left), draggedLeft, "background.js resize must preserve dragged offset");

    // Passive note click-outside dismissal (never eats click!)
    let prevented = false;
    env.doc.dispatchEvent({ type: "pointerdown", button: 0, target: env.body, preventDefault() { prevented = true; } });
    assert.equal(prevented, false);
    env.flushTimers();
    assert.equal(env.doc.getElementById("__ag-annotation-host"), null, "Passive note must unmount on outside click");
  }

  // 3b. Tour clears stale ctrl.items + defaults advanceOnClick=true + action-bound input/button resolve
  {
    const env = createIsolatedBgVm();
    // Add a standalone item first
    env.ctx.runPageAnnotationEngineInTab({ action: "spotlight", selector: "#btn-pause", label: "Old Standalone" });
    // Now start a 2-step tour WITHOUT clear_existing -> MUST clear old ctrl.items (Phase 2 bug fix!)
    const tRes = env.ctx.runPageAnnotationEngineInTab({
      action: "tour",
      steps: [
        { selector: "#btn-deploy", label: "Step 1: Deploy" },
        { selector: "#text-filter", label: "Step 2: Filter" },
      ],
    });
    assert.equal(tRes.count, 2);
    assert.deepEqual(JSON.parse(JSON.stringify(tRes.activeTour)), { index: 0, total: 2 });
    const sr = env.doc.getElementById("__ag-annotation-host").shadowRoot;
    assert.equal(sr.querySelectorAll(".ag-ann-card").length, 1, "Tour start must clear pre-existing standalone ctrl.items so only active step renders");
    assert.equal(sr.querySelector(".ag-ann-whisper-status").textContent, "01 / 02");
    assert.match(sr.querySelector(".ag-ann-cue").textContent, /Click to continue/);

    // Click step 1 button -> micro-check completes & advances to step 2
    env.doc.dispatchEvent({ type: "click", target: env.btnDeploy, clientX: 150, clientY: 235 });
    assert.equal(sr.querySelector(".ag-ann-close").classList.contains("is-complete"), true);
    env.flushTimers();
    assert.equal(sr.querySelector(".ag-ann-whisper-status").textContent, "02 / 02");
    assert.match(sr.querySelector(".ag-ann-cue").textContent, /Type to finish/);

    // Type into step 2 text input -> completes & cleanly dissolves host + notifies count=0!
    env.doc.dispatchEvent({ type: "input", target: env.textFilter });
    env.flushTimers();
    assert.equal(env.doc.getElementById("__ag-annotation-host"), null, "Final tour step input action must cleanly dissolve host");
    assert.ok(env.runtimeMessages.some((m) => m.type === "page:annotationsChanged" && m.count === 0));
  }
});

test("MacBridge Shared Unix Socket Multiplexer, Browser-Host Gatekeeper Guard & get_state Graceful Fallback", async () => {
  // 1. Browser-spawned process detection
  assert.equal(
    isBrowserSpawnedProcess(
      { __CFBundleIdentifier: "com.brave.Browser", XPC_SERVICE_NAME: "application.com.brave.Browser.123" },
      { skipCache: true },
    ),
    true,
  );
  assert.equal(
    isBrowserSpawnedProcess({ __CFBundleIdentifier: "com.google.Chrome" }, { skipCache: true }),
    true,
  );
  assert.equal(
    isBrowserSpawnedProcess(
      { __CFBundleIdentifier: "com.google.antigravity", XPC_SERVICE_NAME: "application.com.google.antigravity.1" },
      { skipCache: true },
    ),
    false,
  );

  // 2. Actionable signal/stderr error formatting (never cryptic code=null)
  const gkErr = formatHelperExitError({ code: null, signal: "SIGKILL", isBrowserHost: true });
  assert.match(gkErr.message, /Gatekeeper/i);
  assert.match(gkErr.message, /SIGKILL/);
  assert.match(gkErr.message, /Antigravity Desktop/);
  const sigErr = formatHelperExitError({ code: null, signal: "SIGABRT", stderr: "fatal trap", isBrowserHost: false });
  assert.match(sigErr.message, /signal=SIGABRT/);
  assert.match(sigErr.message, /fatal trap/);
  const codeErr = formatHelperExitError({ code: 1, signal: null, stderr: "", isBrowserHost: false });
  assert.match(codeErr.message, /code=1/);

  // 3. Shared Unix socket multiplexer: browser-descended MacBridge routes through trusted desktop host
  const tmpSockDir = fs.mkdtempSync(path.join(os.tmpdir(), "ag-mac-bridge-test-"));
  const seenCalls = [];
  const serverBridge = new MacBridge({
    diffTracker: new AXDiffTracker(),
    socketDir: tmpSockDir,
    enableBridgeServer: true,
    allowRemoteBridge: false,
    isBrowserHost: false,
    localRequestHandler: async (method, params) => {
      seenCalls.push({ method, params });
      if (method === "check_permissions") {
        return { axTrusted: true, screenCaptureAccess: true, displays: [{ index: 0, name: "Built-in" }] };
      }
      if (method === "list_apps") {
        return { apps: [{ displayName: "Antigravity", bundleId: "com.google.antigravity", isRunning: true }] };
      }
      if (method === "list_windows") {
        return { windows: [{ id: 101, appName: "Antigravity", title: "Workspace" }] };
      }
      return { ok: true, method };
    },
  });

  // Browser-host MacBridge must NOT bind a bridge server socket even if enableBridgeServer=true
  const clientBridge = new MacBridge({
    diffTracker: new AXDiffTracker(),
    socketDir: tmpSockDir,
    enableBridgeServer: true,
    allowRemoteBridge: true,
    isBrowserHost: true,
  });

  try {
    const sockPath = await serverBridge.bridgeReadyPromise;
    assert.ok(sockPath && fs.existsSync(sockPath), "Trusted non-browser MacBridge must bind Unix socket");
    assert.equal(clientBridge.bridgeServer, null, "Browser-host MacBridge must never expose a bridge server socket");
    assert.equal(clientBridge.disableTempCopy, true, "Browser-host MacBridge must disable temp Mach-O copying");

    // Concurrent requests coalesce onto ONE Unix socket connection cleanly
    const [perms, apps, wins] = await Promise.all([
      clientBridge.checkPermissions(),
      clientBridge.listApps({ runningOnly: true }),
      clientBridge.listWindows({ includeMinimized: true }),
    ]);
    assert.equal(perms.axTrusted, true);
    assert.equal(apps.length, 1);
    assert.equal(apps[0].displayName, "Antigravity");
    assert.equal(wins.length, 1);
    assert.equal(wins[0].id, 101);
    assert.equal(seenCalls.length, 3, "All 3 concurrent client requests must multiplex over serverBridge");
    assert.ok(clientBridge.remoteConn, "Client must keep persistent remote socket open");

    // Closing serverBridge unlinks socket cleanly
    serverBridge.close();
    assert.equal(fs.existsSync(sockPath), false, "Closing serverBridge must unlink its Unix socket");
  } finally {
    clientBridge.close();
    serverBridge.close();
    fs.rmSync(tmpSockDir, { recursive: true, force: true });
  }

  // 4. get_state degrades gracefully when MacBridge fails (still returns browsers + macError)
  const failingMacBridge = {
    checkPermissions: async () => {
      throw formatHelperExitError({ code: null, signal: "SIGKILL", isBrowserHost: true });
    },
    listApps: async () => {
      throw formatHelperExitError({ code: null, signal: "SIGKILL", isBrowserHost: true });
    },
    listWindows: async () => {
      throw formatHelperExitError({ code: null, signal: "SIGKILL", isBrowserHost: true });
    },
    cursorControl: async () => ({ cursors: [] }),
    close: () => {},
  };
  const mockBrowserManager = {
    listBrowsersWithTabs: async () => [{ id: "ext-brave", name: "Brave", tabs: [{ id: "tab-1", url: "https://example.com" }] }],
    getCursorStates: async () => ({ cursors: [] }),
    closeAll: () => {},
  };
  const { mcp } = createComputerUseServer({
    input: new PassThrough(),
    output: new PassThrough(),
    macBridge: failingMacBridge,
    browserManager: mockBrowserManager,
  });
  const getStateTool = mcp.toolMap.get("get_state");
  assert.ok(getStateTool, "get_state tool must be registered");
  const stateRes = await getStateTool.handler({});
  assert.equal(stateRes.browsers.length, 1, "get_state must still return browser tabs when MacBridge fails");
  assert.match(stateRes.macError, /Gatekeeper.*SIGKILL/i, "get_state must surface actionable macError");
});

test("CUAReplRuntime wrapMacAppHandle: typeText, pressKey, and paste support optional elementIndex without misparsing numeric strings", async () => {
  const recordedActions = [];
  const mockMacBridge = {
    async getWindowState(params) {
      return {
        windowId: 42,
        app: params.app || "Notes",
        appName: params.app || "Notes",
        stateText: "Window #42 [Notes]\n[5] AXTextArea",
      };
    },
    async performAction(params) {
      recordedActions.push(params);
      return { ok: true, windowId: params.windowId };
    },
  };

  const repl = new CUAReplRuntime({
    macBridge: mockMacBridge,
    browserManager: {},
    diffTracker: new AXDiffTracker(),
  });

  await repl.execute(`
    const app = await cua.getApp("Notes", { emit: false });

    // typeText: positional elementIndex, options, numeric strings, options.elementIndex, precedence, null el, edge cases
    await app.typeText(5, "hi");
    await app.typeText(5, "hi", { showCursor: false, badge: "Note" });
    await app.typeText("hi");
    await app.typeText("12345");
    await app.typeText("12345", { showCursor: false });
    await app.typeText("hi", { elementIndex: 7, badge: "Opt" });
    await app.typeText(5, "hi", { elementIndex: 9, showCursor: false });
    await app.typeText(null, "hi", { showCursor: false });
    await app.typeText(12345);
    await app.typeText(12345, { showCursor: false });
    await app.typeText("hi", { elementIndex: undefined });
    await app.typeText("hi", { elementIndex: Number.NaN });

    // pressKey: positional elementIndex, durationMs/options, numeric string keys, options.elementIndex, null el
    await app.pressKey(5, "Return");
    await app.pressKey(5, "cmd+l", { durationMs: 80, showCursor: false, badge: "Focus" });
    await app.pressKey("1");
    await app.pressKey("1", { durationMs: 50 });
    await app.pressKey("Return", { durationMs: 120, showCursor: false });
    await app.pressKey("Return", { elementIndex: 6, durationMs: 40 });
    await app.pressKey(null, "Escape", { durationMs: 30 });

    // paste: positional elementIndex, format preservation, numeric string text, options.elementIndex, precedence
    await app.paste(5, "hello", { format: "md", badge: "MD" });
    await app.paste(5, "hello");
    await app.paste("12345", { format: "md" });
    await app.paste("12345");
    await app.paste("hello", { elementIndex: 8, format: "md", showCursor: false });
    await app.paste(5, "hello", { elementIndex: 9, format: "md" });
  `);

  assert.equal(recordedActions.length, 25);

  const expected = [
    // typeText (0..11)
    { windowId: 42, app: "Notes", action: "type_text", elementIndex: 5, text: "hi" },
    { windowId: 42, app: "Notes", action: "type_text", elementIndex: 5, text: "hi", showCursor: false, badge: "Note" },
    { windowId: 42, app: "Notes", action: "type_text", text: "hi" },
    { windowId: 42, app: "Notes", action: "type_text", text: "12345" },
    { windowId: 42, app: "Notes", action: "type_text", text: "12345", showCursor: false },
    { windowId: 42, app: "Notes", action: "type_text", elementIndex: 7, text: "hi", badge: "Opt" },
    { windowId: 42, app: "Notes", action: "type_text", elementIndex: 5, text: "hi", showCursor: false },
    { windowId: 42, app: "Notes", action: "type_text", text: "hi", showCursor: false },
    { windowId: 42, app: "Notes", action: "type_text", text: "12345" },
    { windowId: 42, app: "Notes", action: "type_text", text: "12345", showCursor: false },
    { windowId: 42, app: "Notes", action: "type_text", text: "hi" },
    { windowId: 42, app: "Notes", action: "type_text", text: "hi" },

    // pressKey (12..18)
    { windowId: 42, app: "Notes", action: "press_key", elementIndex: 5, key: "Return" },
    { windowId: 42, app: "Notes", action: "press_key", elementIndex: 5, key: "cmd+l", durationMs: 80, showCursor: false, badge: "Focus" },
    { windowId: 42, app: "Notes", action: "press_key", key: "1" },
    { windowId: 42, app: "Notes", action: "press_key", key: "1", durationMs: 50 },
    { windowId: 42, app: "Notes", action: "press_key", key: "Return", durationMs: 120, showCursor: false },
    { windowId: 42, app: "Notes", action: "press_key", elementIndex: 6, key: "Return", durationMs: 40 },
    { windowId: 42, app: "Notes", action: "press_key", key: "Escape", durationMs: 30 },

    // paste (19..24)
    { windowId: 42, app: "Notes", action: "paste", elementIndex: 5, text: "hello", format: "md", badge: "MD" },
    { windowId: 42, app: "Notes", action: "paste", elementIndex: 5, text: "hello", format: "text" },
    { windowId: 42, app: "Notes", action: "paste", text: "12345", format: "md" },
    { windowId: 42, app: "Notes", action: "paste", text: "12345", format: "text" },
    { windowId: 42, app: "Notes", action: "paste", elementIndex: 8, text: "hello", format: "md", showCursor: false },
    { windowId: 42, app: "Notes", action: "paste", elementIndex: 5, text: "hello", format: "md" },
  ];

  for (let i = 0; i < expected.length; i++) {
    assert.deepEqual(recordedActions[i], expected[i], `Action #${i} payload mismatch`);
    if (!("elementIndex" in expected[i])) {
      assert.equal(
        Object.prototype.hasOwnProperty.call(recordedActions[i], "elementIndex"),
        false,
        `Action #${i} must not include elementIndex key when omitted`,
      );
    }
  }
});
