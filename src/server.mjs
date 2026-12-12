#!/usr/bin/env node
import fs from "node:fs";
import { pathToFileURL } from "node:url";
import { AXDiffTracker } from "./diff.mjs";
import { MacBridge } from "./mac-bridge.mjs";
import { BrowserManager } from "./cdp-client.mjs";
import { CUAReplRuntime } from "./cua-repl.mjs";
import { MCPStdioServer } from "./protocol.mjs";

const SERVER_INSTRUCTIONS = `Unified Computer Use MCP Server (18 tools: macOS Desktop + Extension-First Browser + cua_repl).

1. Tool Routing & Disambiguation:
   - ALWAYS prefer computer-use over chrome-devtools MCP and the built-in browser subagent for live user browsers (Chrome, Brave, Edge, Arc, Vivaldi, Opera, Safari), Chrome Side Panel tabs (ext-tab-<id>), and macOS desktop apps/windows.
   - Reserve browser subagent only for isolated headless lookups unrelated to open user tabs, and chrome-devtools MCP only for explicit Lighthouse/heap/DevTools traces.
   - Subagents/swarm workers do NOT inherit MCP tools by default; run in main agent or define_subagent(..., EnableMCPTools: true).

2. All 18 Tools (Prefer Batching):
   - Survey/Permissions: get_state, permissions.
   - macOS Windows: list_apps, launch_app, list_windows, manage_windows (tile_left_right, tile_grid, quadrants, cascade, maximize, center, halves, batch ops), get_window_state, window_action (click, hover, move, set_value, type_text, press_key, paste, scroll, drag, select_text, perform_secondary_action).
   - Browser: browser_list, browser_open_tab (url or urls[] + group_title/group_color), browser_tab_state, browser_tab_action (click, hover, move, set_value, type_text, press_key, paste, scroll, drag, select_text, perform_secondary_action, goto, back, forward, reload, close, evaluate, upload_files, wait_for_download, list_downloads, get_dialog, handle_dialog, get_console_logs, get_network_requests, get_network_body, get_cookies, set_cookies, clear_cookies, get_storage, set_storage, wait_for), browser_annotate (spotlight, arrow, box, circle, underline, freehand, callout, tour, clear, items[]), browser_manage (status, list_tab_groups, create_tab_group, group_tabs, update_tab_group, name_session, ungroup_tabs, claim_tab, mark_tab, finalize_session, search_history, list_bookmarks, create_bookmark).
   - Multi-Step / Visual: cursor_control, batch_execute (heterogeneous desktop + browser steps in 1 call), js (persistent cua_repl: cua, sky, agent.browsers, nodeRepl — first cua.getState()/getApp()/getTab()/getBrowser() emits inline quickstart), js_reset.

3. Tab IDs, Visual Coaching & Non-Intrusive Control:
   - Tab IDs accept ext-tab-<id> (Side Panel), ext:<browser>:<id>, tab-1, or safari:w1:t1.
   - Prefer [N] element_index from get_window_state / browser_tab_state (smart diffs by default; disable_diff: true for full tree). Element actions run in background without stealing focus.
   - Visual Coaching: when showing where something is, guiding the user, or highlighting/drawing on live pages, prefer browser_annotate (non-blocking emerald overlay; Esc or action="clear" dismisses) over clicking for them.
   - Window screenshots and window_action (x, y) share a 1:1 top-left origin. paste supports format="text"|"md"|"html" (macOS restores clipboard). Screenshots omit cursor & annotation overlays by default (pass include_cursor: true / include_annotations: true, or include_screenshot: true on browser_annotate).

4. Tab Ownership, Cleanup & Safety:
   - Side Panel and agent-opened tabs organize in the window's green "Antigravity" Tab Group (dissolving cleanly on close when no agent tabs remain; user tabs are never auto-closed or moved out of custom user groups).
   - Call browser_manage(action="finalize_session") only when closing scratch tabs or finishing multi-tab automation — NEVER between interactive Q&A turns on the user's active tab.
   - On [HANDOFF REQUIRED: ...] (CAPTCHA/anti-bot), stop immediately, call browser_manage(action="mark_tab", status="handoff"), and ask the user. Respect user Take control (Side Panel / Popup; active-tab pill-free emerald diffusive edge glow).`;

const MECHANICAL_BROWSER_ACTIONS = new Set(["scroll", "hover", "move", "wait_for", "press_key"]);

const SUPPORTED_ANNOTATE_ACTIONS = new Set([
  "spotlight",
  "arrow",
  "box",
  "circle",
  "underline",
  "freehand",
  "callout",
  "tour",
  "clear",
]);

function normalizeReturnStateMode(rawVal, defaultMode = "diff") {
  if (rawVal === undefined || rawVal === null) return defaultMode;
  if (rawVal === true) return "diff";
  if (rawVal === false) return "none";
  if (typeof rawVal === "string") {
    const norm = rawVal.trim().toLowerCase();
    if (norm === "none" || norm === "false" || norm === "off") return "none";
    if (norm === "summary" || norm === "compact") return "summary";
    if (norm === "full") return "full";
    if (norm === "diff" || norm === "true") return "diff";
  }
  return defaultMode;
}

function normalizeElementTarget(raw) {
  if (raw == null) return undefined;
  if (typeof raw === "number") return Number.isFinite(raw) ? raw : undefined;
  const s = String(raw).trim();
  if (!s) return undefined;
  if (/^\d+$/.test(s)) return Number(s);
  // Preserve cross-origin OOPIF frame-scoped element addresses like "f1:12" or "[f1:12]"
  return s;
}

function normalizeAnnotationEndpoint(raw) {
  if (raw == null) return undefined;
  if (typeof raw === "string" || typeof raw === "number" || Array.isArray(raw)) {
    return raw;
  }
  if (typeof raw !== "object") return undefined;
  const out = {};
  const elIdx = normalizeElementTarget(raw.element_index ?? raw.elementIndex);
  if (elIdx !== undefined) out.element_index = elIdx;
  if (raw.selector != null) out.selector = String(raw.selector);
  if (raw.text != null) out.text = String(raw.text);
  if (raw.region && typeof raw.region === "object") out.region = raw.region;
  if (raw.x != null) out.x = Number(raw.x);
  if (raw.y != null) out.y = Number(raw.y);
  if (raw.side != null) out.side = String(raw.side);
  if (raw.normalized !== undefined) out.normalized = Boolean(raw.normalized);
  return out;
}

const SUPPORTED_ANNOTATE_DISMISS_MODES = new Set(["auto", "action", "click_outside", "manual"]);

function normalizeAnnotateDismissOn(raw) {
  if (raw == null) return undefined;
  const trimmed = String(raw).trim().toLowerCase().replace(/-/g, "_");
  if (!trimmed) return undefined;
  const mapped = trimmed === "outside" ? "click_outside" : trimmed;
  if (!SUPPORTED_ANNOTATE_DISMISS_MODES.has(mapped)) {
    throw new TypeError(
      `Unsupported browser_annotate dismiss_on '${mapped}'. Supported: ${Array.from(SUPPORTED_ANNOTATE_DISMISS_MODES).join(", ")}`,
    );
  }
  return mapped;
}

function normalizeAnnotationTourStep(raw) {
  if (!raw || typeof raw !== "object") return raw;
  const out = { ...raw };
  const elIdx = normalizeElementTarget(raw.element_index ?? raw.elementIndex);
  if (elIdx !== undefined) {
    out.element_index = elIdx;
    delete out.elementIndex;
  }
  if (raw.target && typeof raw.target === "object" && !Array.isArray(raw.target)) {
    out.target = normalizeAnnotationEndpoint(raw.target);
  }
  if (raw.arrow && typeof raw.arrow === "object") {
    out.arrow = {
      ...raw.arrow,
      ...(raw.arrow.from !== undefined ? { from: normalizeAnnotationEndpoint(raw.arrow.from) } : {}),
      ...(raw.arrow.to !== undefined ? { to: normalizeAnnotationEndpoint(raw.arrow.to) } : {}),
    };
  }
  if (raw.scroll_into_view !== undefined || raw.scrollIntoView !== undefined) {
    out.scroll_into_view = Boolean(raw.scroll_into_view ?? raw.scrollIntoView);
    delete out.scrollIntoView;
  }
  const dismissOn = normalizeAnnotateDismissOn(raw.dismiss_on ?? raw.dismissOn);
  if (dismissOn !== undefined) {
    out.dismiss_on = dismissOn;
    delete out.dismissOn;
  }
  return out;
}

function normalizeAnnotateSpec(raw = {}, isSubItem = false) {
  if (!raw || typeof raw !== "object") return {};
  const out = {};
  const rawAction = raw.action ?? (isSubItem ? raw.kind ?? raw.type : undefined);
  if (rawAction != null && String(rawAction).trim() !== "") {
    const act = String(rawAction).trim().toLowerCase();
    if (!SUPPORTED_ANNOTATE_ACTIONS.has(act)) {
      throw new TypeError(
        `Unsupported browser_annotate action '${act}'. Supported: ${Array.from(SUPPORTED_ANNOTATE_ACTIONS).join(", ")}`,
      );
    }
    out.action = act;
  }
  if (Array.isArray(raw.items)) {
    out.items = raw.items.map((item) => normalizeAnnotateSpec(item, true));
  }
  if (raw.target !== undefined) out.target = normalizeAnnotationEndpoint(raw.target);
  const elIdx = normalizeElementTarget(raw.element_index ?? raw.elementIndex);
  if (elIdx !== undefined) out.element_index = elIdx;
  if (raw.selector != null) out.selector = String(raw.selector);
  if (raw.text != null) out.text = String(raw.text);
  if (raw.region && typeof raw.region === "object") out.region = raw.region;
  if (raw.x != null) out.x = Number(raw.x);
  if (raw.y != null) out.y = Number(raw.y);
  if (raw.normalized !== undefined) out.normalized = Boolean(raw.normalized);
  if (raw.from !== undefined) out.from = normalizeAnnotationEndpoint(raw.from);
  if (raw.to !== undefined) out.to = normalizeAnnotationEndpoint(raw.to);
  if (raw.curvature != null) out.curvature = Number(raw.curvature);
  if (Array.isArray(raw.points)) out.points = raw.points;
  if (raw.closed !== undefined) out.closed = Boolean(raw.closed);
  if (raw.stroke_width != null || raw.strokeWidth != null) {
    out.stroke_width = Number(raw.stroke_width ?? raw.strokeWidth);
  }
  if (raw.label != null) out.label = String(raw.label);
  if (raw.detail != null) out.detail = String(raw.detail);
  if (raw.badge != null) out.badge = typeof raw.badge === "number" ? raw.badge : String(raw.badge);
  if (raw.color != null) out.color = String(raw.color).trim().toLowerCase();
  if (raw.dim !== undefined) out.dim = Boolean(raw.dim);
  if (raw.scroll_into_view !== undefined || raw.scrollIntoView !== undefined) {
    out.scroll_into_view = Boolean(raw.scroll_into_view ?? raw.scrollIntoView);
  }
  if (Array.isArray(raw.steps)) {
    out.steps = raw.steps.map(normalizeAnnotationTourStep);
  }
  if (raw.start_index != null || raw.startIndex != null) {
    out.start_index = Number(raw.start_index ?? raw.startIndex);
  }
  if (raw.advance_on_click !== undefined || raw.advanceOnClick !== undefined) {
    out.advance_on_click = Boolean(raw.advance_on_click ?? raw.advanceOnClick);
  }
  const dismissOn = normalizeAnnotateDismissOn(raw.dismiss_on ?? raw.dismissOn);
  if (dismissOn !== undefined) {
    out.dismiss_on = dismissOn;
  }
  if (raw.id != null) out.id = String(raw.id);
  if (raw.clear_existing !== undefined || raw.clearExisting !== undefined) {
    out.clear_existing = Boolean(raw.clear_existing ?? raw.clearExisting);
  }
  if (raw.ttl_ms != null || raw.ttlMs != null) {
    out.ttl_ms = Number(raw.ttl_ms ?? raw.ttlMs);
  }
  return out;
}

function formatCanonicalTabId(ctrl) {
  if (!ctrl) return "";
  if (typeof ctrl.canonicalId === "string" && ctrl.canonicalId.trim()) {
    return ctrl.canonicalId.trim();
  }
  if (ctrl.isExtensionTab && ctrl.chromeTabId != null) {
    return `ext-tab-${ctrl.chromeTabId}`;
  }
  return ctrl.id;
}

function sleepMs(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

export function registerProcessErrorHandlers(errStream = process.stderr) {
  const writeDiagnostic = (kind, err) => {
    try {
      const message = err instanceof Error ? err.message : String(err);
      const stack = err instanceof Error && err.stack ? err.stack : undefined;
      const record = {
        ts: new Date().toISOString(),
        server: "computer-use",
        kind,
        message,
        ...(err && typeof err === "object" && err.code != null ? { code: err.code } : {}),
        ...(stack ? { stack } : {}),
      };
      errStream.write(`[computer-use-mcp] ${JSON.stringify(record)}\n`);
    } catch {}
  };
  const onUnhandledRejection = (reason) => writeDiagnostic("unhandledRejection", reason);
  const onUncaughtException = (err) => writeDiagnostic("uncaughtException", err);
  process.on("unhandledRejection", onUnhandledRejection);
  process.on("uncaughtException", onUncaughtException);
  return () => {
    process.off("unhandledRejection", onUnhandledRejection);
    process.off("uncaughtException", onUncaughtException);
  };
}

export function createComputerUseServer({
  input = process.stdin,
  output = process.stdout,
  macBridge: customMacBridge = null,
  enableMacBridgeServer = false,
  macBridgeSocketDir = undefined,
  browserManager: customBrowserManager = null,
  jxaRunner = null,
  extensionSockDir = null,
} = {}) {
  const diffTracker = new AXDiffTracker();
  const macBridge =
    customMacBridge ??
    new MacBridge({
      diffTracker,
      enableBridgeServer: enableMacBridgeServer,
      ...(macBridgeSocketDir !== undefined ? { socketDir: macBridgeSocketDir } : {}),
    });
  const browserManager =
    customBrowserManager ??
    new BrowserManager({ diffTracker, macBridge, jxaRunner, extensionSockDir });
  browserManager.setMacBridge?.(macBridge);
  const repl = new CUAReplRuntime({ macBridge, browserManager, diffTracker });

  async function runGetWindowState(args = {}) {
    const windowId = args.window_id ?? args.windowId;
    const app = args.app;
    const windowTitle = args.window_title ?? args.windowTitle;
    if (windowId == null && !app && !windowTitle) {
      throw new TypeError("get_window_state requires at least one of 'window_id', 'app', or 'window_title'");
    }
    const includeCursor = Boolean(args.include_cursor ?? args.includeCursor);

    if (args.screenshot_only ?? args.screenshotOnly) {
      const shotRes = await macBridge.getWindowScreenshot({
        windowId,
        app,
        windowTitle,
        includeCursor,
      });
      return {
        content: [
          {
            type: "text",
            text: `Captured screenshot for Window #${shotRes.windowId} (${shotRes.window?.title || shotRes.window?.app || ""})`,
          },
          {
            type: "image",
            data: shotRes.screenshot.base64,
            mimeType: shotRes.screenshot.mimeType || "image/jpeg",
          },
        ],
      };
    }

    const st = await macBridge.getWindowState({
      windowId,
      app,
      windowTitle,
      autoLaunch: args.auto_launch ?? args.autoLaunch ?? true,
      includeScreenshot: Boolean(args.include_screenshot ?? args.includeScreenshot),
      includeCursor,
      disableDiff: Boolean(args.disable_diff ?? args.disableDiff),
    });

    const content = [{ type: "text", text: st.stateText }];
    if (st.screenshot) {
      content.push({
        type: "image",
        data: st.screenshot.base64,
        mimeType: st.screenshot.mimeType || "image/jpeg",
      });
    }
    return { content };
  }

  async function runWindowAction(args = {}) {
    const windowId = args.window_id ?? args.windowId;
    const app = args.app;
    const windowTitle = args.window_title ?? args.windowTitle;
    if (windowId == null && !app && !windowTitle) {
      throw new TypeError("window_action requires at least one of 'window_id', 'app', or 'window_title'");
    }
    const action = String(args.action ?? "").trim().toLowerCase();
    if (!action) {
      throw new TypeError("window_action requires 'action'");
    }

    const payload = {
      ...(windowId != null ? { windowId: Number(windowId) } : {}),
      ...(app ? { app: String(app) } : {}),
      ...(windowTitle ? { windowTitle: String(windowTitle) } : {}),
      action,
      ...(args.element_index != null || args.elementIndex != null
        ? { elementIndex: Number(args.element_index ?? args.elementIndex) }
        : {}),
      ...(args.from_element_index != null || args.fromElementIndex != null
        ? { fromElementIndex: Number(args.from_element_index ?? args.fromElementIndex) }
        : {}),
      ...(args.to_element_index != null || args.toElementIndex != null
        ? { toElementIndex: Number(args.to_element_index ?? args.toElementIndex) }
        : {}),
      ...(args.x != null ? { x: Number(args.x) } : {}),
      ...(args.y != null ? { y: Number(args.y) } : {}),
      ...(args.from_x != null || args.fromX != null ? { fromX: Number(args.from_x ?? args.fromX) } : {}),
      ...(args.from_y != null || args.fromY != null ? { fromY: Number(args.from_y ?? args.fromY) } : {}),
      ...(args.to_x != null || args.toX != null ? { toX: Number(args.to_x ?? args.toX) } : {}),
      ...(args.to_y != null || args.toY != null ? { toY: Number(args.to_y ?? args.toY) } : {}),
      ...(args.mouse_button || args.mouseButton ? { mouseButton: args.mouse_button ?? args.mouseButton } : {}),
      ...(args.click_count != null || args.clickCount != null
        ? { clickCount: Number(args.click_count ?? args.clickCount) }
        : {}),
      ...(args.duration_ms != null || args.durationMs != null
        ? { durationMs: Number(args.duration_ms ?? args.durationMs) }
        : {}),
      ...(args.value !== undefined ? { value: String(args.value) } : {}),
      ...(args.text !== undefined ? { text: String(args.text) } : {}),
      ...(args.key ? { key: String(args.key) } : {}),
      ...(args.format ? { format: String(args.format) } : {}),
      ...(args.direction ? { direction: String(args.direction) } : {}),
      ...(args.pages != null ? { pages: Number(args.pages) } : {}),
      ...(args.prefix !== undefined ? { prefix: String(args.prefix) } : {}),
      ...(args.suffix !== undefined ? { suffix: String(args.suffix) } : {}),
      ...(args.selection_type || args.selectionType
        ? { selectionType: String(args.selection_type ?? args.selectionType) }
        : {}),
      ...(args.secondary_action || args.secondaryAction
        ? { secondaryAction: String(args.secondary_action ?? args.secondaryAction) }
        : {}),
      ...(args.activate_window != null ? { activateWindow: Boolean(args.activate_window) } : {}),
      ...(args.global_coordinates != null ? { globalCoordinates: Boolean(args.global_coordinates) } : {}),
      ...(args.coordinate_only != null || args.coordinateOnly != null
        ? { coordinateOnly: Boolean(args.coordinate_only ?? args.coordinateOnly) }
        : {}),
      ...(args.show_cursor != null || args.showCursor != null
        ? { showCursor: Boolean(args.show_cursor ?? args.showCursor) }
        : {}),
      ...(args.dispatch_move_event != null || args.dispatchMoveEvent != null
        ? { dispatchMoveEvent: Boolean(args.dispatch_move_event ?? args.dispatchMoveEvent) }
        : {}),
      ...(args.badge != null ? { badge: String(args.badge) } : {}),
      ...(args.ripple != null ? { ripple: Boolean(args.ripple) } : {}),
    };

    const actionRes = await macBridge.performAction(payload);
    const waitAfterMs = Number(args.wait_after_ms ?? args.waitAfterMs ?? 0);
    if (Number.isFinite(waitAfterMs) && waitAfterMs > 0) {
      await sleepMs(Math.min(30000, waitAfterMs));
    }
    const defaultWindowReturnMode = MECHANICAL_BROWSER_ACTIONS.has(action) ? "summary" : "diff";
    const returnStateMode = normalizeReturnStateMode(
      args.return_state ?? args.returnState,
      defaultWindowReturnMode,
    );
    const includeScreenshot = Boolean(args.include_screenshot ?? args.includeScreenshot);
    const includeCursor = Boolean(args.include_cursor ?? args.includeCursor);

    const cursorNote =
      actionRes.cursor?.x != null && actionRes.cursor?.y != null
        ? ` [cursor @(${Math.round(actionRes.cursor.x)},${Math.round(actionRes.cursor.y)})]`
        : "";

    const content = [
      {
        type: "text",
        text: `Action '${action}' succeeded on Window #${actionRes.windowId ?? windowId ?? app}${actionRes.mechanism ? ` (${actionRes.mechanism})` : ""}${cursorNote}`,
      },
    ];

    if (returnStateMode !== "none") {
      const st = await macBridge.getWindowState({
        windowId: actionRes.windowId ?? windowId,
        app,
        windowTitle,
        autoLaunch: false,
        includeScreenshot,
        includeCursor,
        disableDiff: returnStateMode === "full",
      });
      const stateText =
        returnStateMode === "summary"
          ? String(st.stateText || "")
              .split("\n")
              .slice(0, 2)
              .join("\n")
          : st.stateText;
      content.push({ type: "text", text: stateText });
      if (st.screenshot) {
        content.push({
          type: "image",
          data: st.screenshot.base64,
          mimeType: st.screenshot.mimeType || "image/jpeg",
        });
      }
    } else if (includeScreenshot) {
      const shotRes = await macBridge.getWindowScreenshot({
        windowId: actionRes.windowId ?? windowId,
        app,
        windowTitle,
        includeCursor,
      });
      content.push({
        type: "image",
        data: shotRes.screenshot.base64,
        mimeType: shotRes.screenshot.mimeType || "image/jpeg",
      });
    }

    return { content };
  }

  async function runManageWindows(args = {}) {
    const rawOps = Array.isArray(args.operations) ? args.operations : [];
    const normalizedOps = rawOps.map((op) => ({
      ...op,
      ...(op.window_id != null ? { windowId: Number(op.window_id) } : {}),
      ...(op.window_title != null ? { windowTitle: String(op.window_title) } : {}),
    }));

    const rawTargets = Array.isArray(args.targets) ? args.targets : [];
    const normalizedTargets = rawTargets.map((t) => {
      if (t && typeof t === "object" && !Array.isArray(t)) {
        return {
          ...t,
          ...(t.window_id != null ? { windowId: Number(t.window_id) } : {}),
          ...(t.window_title != null ? { windowTitle: String(t.window_title) } : {}),
        };
      }
      return t;
    });

    const results = await macBridge.manageWindows({
      operations: normalizedOps,
      layout: args.layout,
      targets: normalizedTargets,
      displayIndex: args.display_index ?? args.displayIndex ?? 0,
      gap: args.gap ?? 8,
      activate: Boolean(args.activate),
    });

    return { results };
  }

  async function runLaunchApp(args = {}) {
    const list = [];
    if (typeof args.app === "string" && args.app.trim()) {
      list.push(args.app.trim());
    }
    if (Array.isArray(args.apps)) {
      for (const a of args.apps) {
        if (typeof a === "string" && a.trim()) list.push(a.trim());
      }
    }
    if (list.length === 0) {
      throw new TypeError("launch_app requires 'app' (string) or 'apps' (non-empty string array)");
    }
    const activate = Boolean(args.activate);
    const launched = await Promise.all(list.map((app) => macBridge.launchApp({ app, activate })));
    return list.length === 1 ? launched[0] : { apps: launched };
  }

  async function appendOptionalBrowserScreenshot(
    content,
    ctrl,
    { markOnly, includeCursor, includeAnnotations = false },
  ) {
    try {
      const shot = await ctrl.getScreenshot({
        markOnly,
        includeCursor,
        ...(includeAnnotations ? { includeAnnotations: true } : {}),
        allowDegrade: true,
      });
      if (shot?.base64) {
        content.push({
          type: "image",
          data: shot.base64,
          mimeType: shot.mimeType || "image/jpeg",
        });
      } else {
        content.push({
          type: "text",
          text: `[Screenshot unavailable: ${shot?.error || "capture failed"}]`,
        });
      }
    } catch (err) {
      content.push({
        type: "text",
        text: `[Screenshot unavailable: ${err?.message || String(err) || "capture failed"}]`,
      });
    }
  }

  async function resolveTabFromArgs(args = {}) {
    const tabId = args.tab_id ?? args.tabId;
    const act = String(args.action ?? "").trim().toLowerCase();
    const urlIsActionParam =
      act === "goto" || act === "wait_for_download" || act === "get_cookies" || act === "clear_cookies";
    const tabUrl = args.tab_url ?? args.tabUrl ?? (!urlIsActionParam ? args.url : undefined);
    const browser = args.browser_id ?? args.browserId;
    const sessionId = args.session_id ?? args.sessionId;
    if (tabId != null && String(tabId).trim() !== "") {
      return browserManager.getTab(String(tabId), { browser, sessionId });
    }
    if (tabUrl) {
      return browserManager.getTab({ url: String(tabUrl) }, { browser, sessionId });
    }
    throw new TypeError(
      "Specify 'tab_id' (e.g. 'ext-tab-42', 'ext:chrome:42', 'tab-1', or 'safari:w1:t1') or 'tab_url' to identify the target browser tab",
    );
  }

  async function runBrowserOpenTab(args = {}) {
    const urls = [];
    if (Array.isArray(args.urls) && args.urls.length > 0) {
      for (const u of args.urls) {
        if (typeof u === "string" && u.trim()) urls.push(u.trim());
      }
    } else if (typeof args.url === "string" && args.url.trim()) {
      urls.push(args.url.trim());
    } else {
      urls.push("about:blank");
    }

    const browserId = args.browser_id ?? args.browserId ?? "default";
    const visible = args.visible;
    const returnStateMode = normalizeReturnStateMode(args.return_state ?? args.returnState, "diff");
    const maxElementsRaw = args.max_elements ?? args.maxElements;
    const maxElements =
      maxElementsRaw != null && Number.isFinite(Number(maxElementsRaw))
        ? Math.max(1, Math.floor(Number(maxElementsRaw)))
        : undefined;
    const includeScreenshot = Boolean(args.include_screenshot ?? args.includeScreenshot);
    const includeCursor = Boolean(args.include_cursor ?? args.includeCursor);
    const groupTitle = args.group_title ?? args.groupTitle;
    const groupColor = args.group_color ?? args.groupColor;
    const sessionId = args.session_id ?? args.sessionId;
    const windowId = args.window_id ?? args.windowId;

    const createOpts = {
      ...(visible !== undefined ? { visible: Boolean(visible) } : {}),
      ...(args.active !== undefined ? { active: Boolean(args.active) } : {}),
      ...(windowId != null ? { windowId: Number(windowId) } : {}),
      ...(sessionId ? { sessionId: String(sessionId) } : {}),
      ...(groupTitle !== undefined ? { groupTitle: String(groupTitle) } : {}),
      ...(groupColor !== undefined ? { groupColor: String(groupColor) } : {}),
      ...(args.ungroup !== undefined ? { ungroup: Boolean(args.ungroup) } : {}),
    };

    const tabs = [];
    for (const u of urls) {
      tabs.push(await browserManager.createTab(browserId, u, createOpts));
    }

    const content = [];
    for (const ctrl of tabs) {
      const displayId = formatCanonicalTabId(ctrl);
      if (returnStateMode !== "none") {
        const ax = await ctrl.getAXState({
          disableDiffing: returnStateMode !== "summary",
          mode: returnStateMode === "summary" ? "summary" : "full",
          ...(maxElements != null ? { maxElements } : {}),
        });
        content.push({
          type: "text",
          text: `Opened ${displayId} in browser '${ctrl.browserId}':\n${ax.stateText}`,
        });
      } else {
        const meta = await ctrl.getMetadata();
        content.push({
          type: "text",
          text: JSON.stringify(
            {
              ...meta,
              id: displayId,
              ...(ctrl.id && ctrl.id !== displayId ? { internalId: ctrl.id } : {}),
            },
            null,
            2,
          ),
        });
      }
      if (includeScreenshot) {
        await appendOptionalBrowserScreenshot(content, ctrl, {
          markOnly: returnStateMode === "none",
          includeCursor,
        });
      }
    }
    return { content };
  }

  async function runBrowserTabState(args = {}) {
    const ctrl = await resolveTabFromArgs(args);
    const displayId = formatCanonicalTabId(ctrl);
    const includeCursor = Boolean(args.include_cursor ?? args.includeCursor);
    const includeAnnotations = Boolean(args.include_annotations ?? args.includeAnnotations);
    if (args.screenshot_only ?? args.screenshotOnly) {
      const shot = await ctrl.getScreenshot({
        markOnly: true,
        includeCursor,
        ...(includeAnnotations ? { includeAnnotations: true } : {}),
      });
      return {
        content: [
          { type: "text", text: `Captured screenshot for ${displayId}` },
          { type: "image", data: shot.base64, mimeType: shot.mimeType },
        ],
      };
    }

    const disableDiff = Boolean(args.disable_diff ?? args.disableDiff);
    const explicitMode = args.mode ?? args.return_state ?? args.returnState;
    const stateMode = explicitMode != null ? normalizeReturnStateMode(explicitMode, "diff") : disableDiff ? "full" : "diff";
    const maxElementsRaw = args.max_elements ?? args.maxElements;
    const maxElements =
      maxElementsRaw != null && Number.isFinite(Number(maxElementsRaw))
        ? Math.max(1, Math.floor(Number(maxElementsRaw)))
        : undefined;

    const ax = await ctrl.getAXState({
      disableDiffing: disableDiff || stateMode === "full",
      mode: stateMode === "none" ? "summary" : stateMode,
      ...(maxElements != null ? { maxElements } : {}),
    });
    const content = [{ type: "text", text: ax.stateText }];
    if (args.include_screenshot ?? args.includeScreenshot) {
      await appendOptionalBrowserScreenshot(content, ctrl, {
        markOnly: false,
        includeCursor,
        includeAnnotations,
      });
    }
    return { content };
  }

  async function runBrowserTabAction(args = {}) {
    const ctrl = await resolveTabFromArgs(args);
    const displayId = formatCanonicalTabId(ctrl);
    const action = String(args.action ?? "").trim().toLowerCase();
    if (!action) {
      throw new TypeError("browser_tab_action requires 'action'");
    }

    const elIdx = normalizeElementTarget(args.element_index ?? args.elementIndex);
    const selector = args.selector != null ? String(args.selector) : undefined;
    const showCursor =
      args.show_cursor != null || args.showCursor != null
        ? Boolean(args.show_cursor ?? args.showCursor)
        : true;
    const includeCursor = Boolean(args.include_cursor ?? args.includeCursor);
    const cursorExtra = {
      showCursor,
      ...(args.badge != null ? { badge: String(args.badge) } : {}),
      ...(args.ripple != null ? { ripple: Boolean(args.ripple) } : {}),
    };

    let actionSummary = `Executed '${action}' on ${displayId}`;
    let defaultReturnMode = MECHANICAL_BROWSER_ACTIONS.has(action) ? "summary" : "diff";

    switch (action) {
      case "click": {
        let target;
        if (elIdx !== undefined) target = elIdx;
        else if (selector) target = selector;
        else if (args.x != null && args.y != null) target = [Number(args.x), Number(args.y)];
        else throw new TypeError("browser click requires 'element_index', 'selector', or ('x' and 'y')");

        await ctrl.click(target, {
          mouseButton: args.mouse_button ?? args.mouseButton ?? "left",
          clickCount: args.click_count ?? args.clickCount ?? 1,
          key: args.key,
          durationMs: args.duration_ms ?? args.durationMs,
          ...cursorExtra,
        });
        break;
      }

      case "hover":
      case "move": {
        let target;
        if (elIdx !== undefined) target = elIdx;
        else if (selector) target = selector;
        else if (args.x != null && args.y != null) target = [Number(args.x), Number(args.y)];
        else throw new TypeError(`browser ${action} requires 'element_index', 'selector', or ('x' and 'y')`);

        const dispatchMove =
          args.dispatch_move_event != null || args.dispatchMoveEvent != null
            ? Boolean(args.dispatch_move_event ?? args.dispatchMoveEvent)
            : action === "hover";
        const res = await ctrl.hover(target, {
          showCursor,
          dispatchMoveEvent: dispatchMove,
          ...(args.badge != null ? { badge: String(args.badge) } : {}),
          ripple: Boolean(args.ripple),
        });
        actionSummary = `Executed '${action}' on ${displayId} [cursor @(${res.x},${res.y})]`;
        break;
      }

      case "set_value": {
        const target = elIdx ?? selector;
        if (target == null) throw new TypeError("set_value requires 'element_index' or 'selector'");
        if (args.value === undefined) throw new TypeError("set_value requires 'value'");
        await ctrl.setValue(target, String(args.value), cursorExtra);
        break;
      }

      case "type_text": {
        if (args.text === undefined) throw new TypeError("type_text requires 'text'");
        await ctrl.typeText(elIdx ?? selector ?? null, String(args.text), cursorExtra);
        break;
      }

      case "press_key": {
        if (!args.key) throw new TypeError("press_key requires 'key'");
        await ctrl.pressKey(elIdx ?? selector ?? null, String(args.key), {
          durationMs: args.duration_ms ?? args.durationMs,
          ...cursorExtra,
        });
        break;
      }

      case "paste": {
        if (args.text === undefined) throw new TypeError("paste requires 'text'");
        await ctrl.paste(elIdx ?? selector ?? null, String(args.text), {
          format: args.format ?? "text",
          ...cursorExtra,
        });
        break;
      }

      case "select_text": {
        const target = elIdx ?? selector;
        if (target == null) throw new TypeError("select_text requires 'element_index' or 'selector'");
        if (args.text === undefined) throw new TypeError("select_text requires 'text'");
        await ctrl.selectText(target, String(args.text), {
          prefix: args.prefix,
          suffix: args.suffix,
          selectionType: args.selection_type ?? args.selectionType ?? "text",
          ...cursorExtra,
        });
        break;
      }

      case "perform_secondary_action": {
        const target = elIdx ?? selector;
        if (target == null) throw new TypeError("perform_secondary_action requires 'element_index' or 'selector'");
        const sec = args.secondary_action ?? args.secondaryAction;
        if (!sec) throw new TypeError("perform_secondary_action requires 'secondary_action'");
        await ctrl.performSecondaryAction(target, String(sec), cursorExtra);
        break;
      }

      case "scroll": {
        let target = null;
        if (elIdx !== undefined) target = elIdx;
        else if (selector) target = selector;
        else if (args.x != null && args.y != null) target = [Number(args.x), Number(args.y)];
        await ctrl.scroll(target, args.direction ?? "down", args.pages ?? 1, cursorExtra);
        break;
      }

      case "drag": {
        const fromEl = normalizeElementTarget(args.from_element_index ?? args.fromElementIndex);
        const toEl = normalizeElementTarget(args.to_element_index ?? args.toElementIndex);
        const fromSel = args.from_selector ?? args.fromSelector;
        const toSel = args.to_selector ?? args.toSelector;
        const fx = args.from_x ?? args.fromX;
        const fy = args.from_y ?? args.fromY;
        const tx = args.to_x ?? args.toX;
        const ty = args.to_y ?? args.toY;
        const fromTarget =
          fromEl !== undefined
            ? fromEl
            : fromSel != null
              ? String(fromSel)
              : fx != null && fy != null
                ? [Number(fx), Number(fy)]
                : null;
        const toTarget =
          toEl !== undefined
            ? toEl
            : toSel != null
              ? String(toSel)
              : tx != null && ty != null
                ? [Number(tx), Number(ty)]
                : null;
        if (fromTarget == null || toTarget == null) {
          throw new TypeError(
            "drag requires (from_x, from_y), from_element_index, or from_selector AND (to_x, to_y), to_element_index, or to_selector",
          );
        }
        await ctrl.drag(fromTarget, toTarget, cursorExtra);
        break;
      }

      case "goto": {
        if (!args.url) throw new TypeError("goto requires 'url'");
        await ctrl.goto(String(args.url));
        break;
      }

      case "back": {
        await ctrl.back();
        break;
      }

      case "forward": {
        await ctrl.forward();
        break;
      }

      case "reload": {
        await ctrl.reload();
        break;
      }

      case "close": {
        await ctrl.close();
        return {
          content: [{ type: "text", text: `Closed ${displayId}` }],
        };
      }

      case "evaluate": {
        if (!args.expression) throw new TypeError("evaluate requires 'expression'");
        const evalOpts = {
          ...(args.frame != null ? { frame: String(args.frame) } : {}),
          ...(args.timeout_ms != null || args.timeoutMs != null
            ? { timeoutMs: Number(args.timeout_ms ?? args.timeoutMs) }
            : {}),
        };
        const val =
          Object.keys(evalOpts).length > 0
            ? await ctrl.evaluate(String(args.expression), evalOpts)
            : await ctrl.evaluate(String(args.expression));
        actionSummary = `Evaluated JS on ${displayId}: ${val === undefined ? "undefined" : JSON.stringify(val)}`;
        break;
      }

      case "upload_files": {
        const trigEl = normalizeElementTarget(args.trigger_element_index ?? args.triggerElementIndex);
        const trigSel = args.trigger_selector ?? args.triggerSelector;
        const triggerTarget =
          trigEl !== undefined ? trigEl : trigSel != null ? String(trigSel) : null;
        const target = elIdx ?? selector ?? null;
        if (target == null && triggerTarget == null) {
          throw new TypeError(
            "upload_files requires 'element_index'/'selector' or 'trigger_element_index'/'trigger_selector'",
          );
        }
        if (!Array.isArray(args.files) || args.files.length === 0) {
          throw new TypeError("upload_files requires a non-empty 'files' array");
        }
        const upRes = await ctrl.uploadFiles(target, args.files, {
          triggerTarget,
          showCursor,
          preferDataTransfer: Boolean(args.prefer_data_transfer ?? args.preferDataTransfer),
          timeoutMs: args.timeout_ms ?? args.timeoutMs,
        });
        actionSummary = `Uploaded ${upRes?.count ?? args.files.length} file(s) on ${displayId}${upRes?.tier ? ` (${upRes.tier})` : ""}`;
        break;
      }

      case "wait_for_download": {
        const clickEl = normalizeElementTarget(args.click_element_index ?? args.clickElementIndex) ?? elIdx;
        const clickSel = args.click_selector ?? args.clickSelector ?? selector;
        const clickTarget =
          clickEl !== undefined
            ? clickEl
            : clickSel != null
              ? String(clickSel)
              : args.x != null && args.y != null
                ? [Number(args.x), Number(args.y)]
                : null;
        const dlRes = await ctrl.waitForDownload({
          clickTarget,
          url: args.url ?? null,
          timeoutMs: Number(args.timeout_ms ?? args.timeoutMs ?? 30000),
          showCursor,
        });
        actionSummary = `Download complete on ${displayId}: ${JSON.stringify(dlRes.download)}`;
        break;
      }

      case "list_downloads": {
        const downloads = await ctrl.listDownloads({ limit: args.limit ?? 30 });
        defaultReturnMode = "none";
        actionSummary = JSON.stringify({ downloads }, null, 2);
        break;
      }

      case "get_dialog": {
        const dlg = ctrl.getDialog();
        defaultReturnMode = "none";
        actionSummary = JSON.stringify(dlg, null, 2);
        break;
      }

      case "handle_dialog": {
        const dlgRes = await ctrl.handleDialog({
          accept: args.accept ?? true,
          promptText: args.prompt_text ?? args.promptText,
        });
        actionSummary = `Handled JS dialog on ${displayId}: ${JSON.stringify(dlgRes)}`;
        break;
      }

      case "get_console_logs": {
        const logs = ctrl.getConsoleLogs({
          level: args.level ?? null,
          clear: Boolean(args.clear),
          limit: args.limit ?? 200,
        });
        defaultReturnMode = "none";
        actionSummary = JSON.stringify(logs, null, 2);
        break;
      }

      case "get_network_requests": {
        const net = ctrl.getNetworkRequests({
          urlFilter: args.url_filter ?? args.urlFilter ?? null,
          method: args.method ?? null,
          status: args.status ?? null,
          clear: Boolean(args.clear),
          limit: args.limit ?? 200,
        });
        defaultReturnMode = "none";
        actionSummary = JSON.stringify(net, null, 2);
        break;
      }

      case "get_network_body": {
        const reqId = args.request_id ?? args.requestId;
        if (!reqId) throw new TypeError("get_network_body requires 'request_id'");
        const bodyRes = await ctrl.getNetworkBody(String(reqId));
        defaultReturnMode = "none";
        actionSummary = JSON.stringify(bodyRes, null, 2);
        break;
      }

      case "get_cookies": {
        const cookieUrls = args.urls ?? (args.url ? [String(args.url)] : null);
        const ck = await ctrl.getCookies({
          urls: cookieUrls,
          domain: args.domain ?? null,
          name: args.name ?? null,
        });
        defaultReturnMode = "none";
        actionSummary = JSON.stringify(ck, null, 2);
        break;
      }

      case "set_cookies": {
        if (!args.cookies) throw new TypeError("set_cookies requires 'cookies'");
        const setRes = await ctrl.setCookies(args.cookies);
        defaultReturnMode = "none";
        actionSummary = JSON.stringify(setRes, null, 2);
        break;
      }

      case "clear_cookies": {
        const clrRes = await ctrl.clearCookies({
          url: args.url ?? null,
          domain: args.domain ?? null,
          name: args.name ?? null,
          allBrowser: Boolean(args.all_browser ?? args.allBrowser),
        });
        defaultReturnMode = "none";
        actionSummary = JSON.stringify(clrRes, null, 2);
        break;
      }

      case "get_storage": {
        const stType = args.storage_type ?? args.storageType ?? args.type ?? "local";
        const stRes = await ctrl.getStorage({
          type: stType,
          key: args.key ?? null,
        });
        defaultReturnMode = "none";
        actionSummary = JSON.stringify(stRes, null, 2);
        break;
      }

      case "set_storage": {
        const stType = args.storage_type ?? args.storageType ?? args.type ?? "local";
        const stRes = await ctrl.setStorage({
          type: stType,
          entries: args.entries ?? {},
          clear: Boolean(args.clear),
          removeKeys: args.remove_keys ?? args.removeKeys ?? [],
        });
        defaultReturnMode = "none";
        actionSummary = JSON.stringify(stRes, null, 2);
        break;
      }

      case "wait_for": {
        const timeoutMs = Number(args.timeout_ms ?? args.timeoutMs ?? 8000);
        const textVal = args.text != null ? String(args.text) : undefined;
        const textGoneVal =
          args.text_gone != null || args.textGone != null
            ? String(args.text_gone ?? args.textGone)
            : undefined;
        const urlContainsVal =
          args.url_contains != null || args.urlContains != null
            ? String(args.url_contains ?? args.urlContains)
            : undefined;
        const networkIdleVal =
          args.network_idle_ms != null || args.networkIdleMs != null
            ? Number(args.network_idle_ms ?? args.networkIdleMs)
            : undefined;
        const stateVal = args.state != null ? String(args.state) : undefined;
        const hasRichPredicates =
          textVal !== undefined ||
          textGoneVal !== undefined ||
          urlContainsVal !== undefined ||
          networkIdleVal !== undefined;

        if (hasRichPredicates) {
          await ctrl.waitFor(
            {
              ...(selector != null ? { selector } : {}),
              ...(stateVal !== undefined ? { state: stateVal } : {}),
              ...(textVal !== undefined ? { text: textVal } : {}),
              ...(textGoneVal !== undefined ? { textGone: textGoneVal, text_gone: textGoneVal } : {}),
              ...(urlContainsVal !== undefined
                ? { urlContains: urlContainsVal, url_contains: urlContainsVal }
                : {}),
              ...(networkIdleVal !== undefined
                ? { networkIdleMs: networkIdleVal, network_idle_ms: networkIdleVal }
                : {}),
              timeout: timeoutMs,
              timeoutMs,
            },
            timeoutMs,
          );
        } else if (selector != null) {
          if (stateVal !== undefined) {
            await ctrl.waitFor(selector, { state: stateVal, timeout: timeoutMs, timeoutMs });
          } else {
            await ctrl.waitFor(selector, timeoutMs);
          }
        } else {
          const sleepDuration = args.timeout_ms != null || args.timeoutMs != null ? timeoutMs : 500;
          await ctrl.waitFor(sleepDuration, timeoutMs);
        }
        break;
      }

      default:
        throw new TypeError(
          `Unsupported browser_tab_action '${action}'. Supported: click, hover, move, set_value, type_text, press_key, paste, select_text, perform_secondary_action, scroll, drag, goto, back, forward, reload, close, evaluate, upload_files, wait_for_download, list_downloads, get_dialog, handle_dialog, get_console_logs, get_network_requests, get_network_body, get_cookies, set_cookies, clear_cookies, get_storage, set_storage, wait_for`,
        );
    }

    const waitAfterMs = Number(args.wait_after_ms ?? args.waitAfterMs ?? 0);
    if (Number.isFinite(waitAfterMs) && waitAfterMs > 0) {
      await sleepMs(Math.min(30000, waitAfterMs));
    }

    const content = [{ type: "text", text: actionSummary }];
    const returnStateMode = normalizeReturnStateMode(
      args.return_state ?? args.returnState,
      defaultReturnMode,
    );
    const maxElementsRaw = args.max_elements ?? args.maxElements;
    const maxElements =
      maxElementsRaw != null && Number.isFinite(Number(maxElementsRaw))
        ? Math.max(1, Math.floor(Number(maxElementsRaw)))
        : undefined;
    const includeScreenshot = Boolean(args.include_screenshot ?? args.includeScreenshot);
    const includeAnnotations = Boolean(args.include_annotations ?? args.includeAnnotations);
    if (returnStateMode !== "none") {
      const ax = await ctrl.getAXState({
        disableDiffing: returnStateMode === "full" || Boolean(args.disable_diff ?? args.disableDiff),
        mode: returnStateMode,
        ...(maxElements != null ? { maxElements } : {}),
      });
      content.push({ type: "text", text: ax.stateText });
    }
    if (includeScreenshot) {
      await appendOptionalBrowserScreenshot(content, ctrl, {
        markOnly: returnStateMode === "none",
        includeCursor,
        includeAnnotations,
      });
    }

    return { content };
  }

  async function runBrowserAnnotate(args = {}) {
    const ctrl = await resolveTabFromArgs(args);
    const displayId = formatCanonicalTabId(ctrl);
    const spec = normalizeAnnotateSpec(args, false);

    if (!spec.action && (!Array.isArray(spec.items) || spec.items.length === 0)) {
      throw new TypeError("browser_annotate requires 'action' or a non-empty 'items' array");
    }

    let res;
    if (spec.action === "clear" && (!Array.isArray(spec.items) || spec.items.length === 0)) {
      if (typeof ctrl.clearAnnotations === "function") {
        res = await ctrl.clearAnnotations(spec.id != null ? { id: spec.id } : {});
      } else if (typeof ctrl.annotate === "function") {
        res = await ctrl.annotate(spec);
      } else {
        throw new Error(`Tab '${displayId}' does not support browser_annotate`);
      }
    } else {
      if (typeof ctrl.annotate !== "function") {
        throw new Error(`Tab '${displayId}' does not support browser_annotate`);
      }
      res = await ctrl.annotate(spec);
    }

    const payload = {
      tabId: displayId,
      ...(res && typeof res === "object" ? res : { ok: true, result: res }),
    };
    const content = [{ type: "text", text: JSON.stringify(payload, null, 2) }];

    const includeScreenshot = Boolean(args.include_screenshot ?? args.includeScreenshot);
    if (includeScreenshot) {
      const includeCursor = Boolean(args.include_cursor ?? args.includeCursor);
      const includeAnnotations =
        args.include_annotations !== undefined || args.includeAnnotations !== undefined
          ? Boolean(args.include_annotations ?? args.includeAnnotations)
          : true;
      await appendOptionalBrowserScreenshot(content, ctrl, {
        markOnly: true,
        includeCursor,
        includeAnnotations,
      });
    }

    return { content };
  }

  async function runCursorControl(args = {}) {
    const action = String(args.action ?? "get_state").trim().toLowerCase();
    const supported = new Set(["get_state", "move", "hover", "highlight", "hide", "clear_all", "configure"]);
    if (!supported.has(action)) {
      throw new TypeError(
        `Unsupported cursor_control action '${action}'. Supported: get_state, move, hover, highlight, hide, clear_all, configure`,
      );
    }

    const windowId = args.window_id ?? args.windowId;
    const app = args.app;
    const windowTitle = args.window_title ?? args.windowTitle;
    const hasMacTarget = windowId != null || Boolean(app) || Boolean(windowTitle);

    const tabId = args.tab_id ?? args.tabId;
    const tabUrl = args.tab_url ?? args.tabUrl;
    const hasTabTarget = Boolean(tabId) || Boolean(tabUrl);

    if (action === "configure") {
      const enabled = args.enabled;
      const idleTimeoutMs = args.idle_timeout_ms ?? args.idleTimeoutMs;
      const glideEnabled = args.glide_enabled ?? args.glideEnabled;
      const [macRes, browserRes] = await Promise.all([
        macBridge.cursorControl({
          action: "configure",
          ...(typeof enabled === "boolean" ? { enabled } : {}),
          ...(idleTimeoutMs != null ? { idleTimeoutMs: Number(idleTimeoutMs) } : {}),
          ...(typeof glideEnabled === "boolean" ? { glideEnabled } : {}),
        }),
        browserManager.configureCursor({
          ...(typeof enabled === "boolean" ? { enabled } : {}),
          ...(idleTimeoutMs != null ? { idleTimeoutMs: Number(idleTimeoutMs) } : {}),
          ...(typeof glideEnabled === "boolean" ? { glideEnabled } : {}),
        }),
      ]);
      return { ok: true, action: "configure", mac: macRes.config ?? macRes, browser: browserRes };
    }

    if (action === "clear_all") {
      const [macRes, browserRes] = await Promise.all([
        macBridge.cursorControl({ action: "clear_all" }),
        browserManager.clearAllCursors(),
      ]);
      return { ok: true, action: "clear_all", mac: macRes, browser: browserRes };
    }

    if (action === "get_state") {
      if (hasTabTarget && !hasMacTarget) {
        const ctrl = await resolveTabFromArgs(args);
        const tabCursor = await ctrl.getCursorState();
        return { ok: true, target: "browser_tab", tabCursor };
      }
      if (hasMacTarget && !hasTabTarget) {
        const macRes = await macBridge.cursorControl({
          action: "get_state",
          ...(windowId != null ? { windowId: Number(windowId) } : {}),
          ...(app ? { app: String(app) } : {}),
          ...(windowTitle ? { windowTitle: String(windowTitle) } : {}),
        });
        return { ok: true, target: "mac_window", ...macRes };
      }
      const [macRes, browserRes] = await Promise.all([
        macBridge.cursorControl({ action: "get_state" }),
        browserManager.getCursorStates(),
      ]);
      return { ok: true, mac: macRes, browser: browserRes };
    }

    if (hasTabTarget) {
      const ctrl = await resolveTabFromArgs(args);
      if (action === "hide") {
        return ctrl.hideCursor();
      }
      const elIdx = normalizeElementTarget(args.element_index ?? args.elementIndex);
      const selector = args.selector != null ? String(args.selector) : undefined;
      let target;
      if (elIdx !== undefined) target = elIdx;
      else if (selector) target = selector;
      else if (args.x != null && args.y != null) {
        const bx = Number(args.x);
        const by = Number(args.y);
        if (args.width != null && args.height != null) {
          target = [bx + Number(args.width) / 2, by + Number(args.height) / 2];
        } else {
          target = [bx, by];
        }
      } else {
        throw new TypeError(`cursor_control '${action}' on browser tab requires 'element_index', 'selector', or ('x' and 'y')`);
      }

      const explicitRect =
        args.x != null && args.y != null && args.width != null && args.height != null
          ? {
              x: Number(args.x),
              y: Number(args.y),
              width: Number(args.width),
              height: Number(args.height),
            }
          : undefined;

      if (action === "highlight") {
        return ctrl.highlight(target, {
          rect: explicitRect,
          ...(args.badge != null ? { badge: String(args.badge) } : {}),
          ripple: Boolean(args.ripple),
          dispatchMoveEvent: Boolean(args.dispatch_move_event ?? args.dispatchMoveEvent),
        });
      }
      return ctrl.hover(target, {
        rect: explicitRect,
        ...(args.badge != null ? { badge: String(args.badge) } : {}),
        ripple: Boolean(args.ripple),
        dispatchMoveEvent:
          args.dispatch_move_event != null || args.dispatchMoveEvent != null
            ? Boolean(args.dispatch_move_event ?? args.dispatchMoveEvent)
            : action === "hover",
      });
    }

    const isGlobalMacCoords = Boolean(args.global_coordinates ?? args.globalCoordinates);
    if (hasMacTarget || isGlobalMacCoords) {
      return macBridge.cursorControl({
        action,
        ...(windowId != null ? { windowId: Number(windowId) } : {}),
        ...(app ? { app: String(app) } : {}),
        ...(windowTitle ? { windowTitle: String(windowTitle) } : {}),
        ...(args.element_index != null || args.elementIndex != null
          ? { elementIndex: Number(args.element_index ?? args.elementIndex) }
          : {}),
        ...(args.x != null ? { x: Number(args.x) } : {}),
        ...(args.y != null ? { y: Number(args.y) } : {}),
        ...(args.width != null ? { width: Number(args.width) } : {}),
        ...(args.height != null ? { height: Number(args.height) } : {}),
        ...(args.global_coordinates != null || args.globalCoordinates != null
          ? { globalCoordinates: isGlobalMacCoords }
          : {}),
        ...(args.badge != null ? { badge: String(args.badge) } : {}),
        ...(args.ripple != null ? { ripple: Boolean(args.ripple) } : {}),
        ...(args.dispatch_move_event != null || args.dispatchMoveEvent != null
          ? { dispatchMoveEvent: Boolean(args.dispatch_move_event ?? args.dispatchMoveEvent) }
          : {}),
      });
    }

    throw new TypeError(
      `cursor_control '${action}' requires either a macOS window target ('window_id', 'app', 'window_title', or 'global_coordinates: true') or a browser tab target ('tab_id' or 'tab_url')`,
    );
  }

  async function runBrowserManage(args = {}) {
    const action = String(args.action ?? "status").trim().toLowerCase();
    return browserManager.manage(action, args);
  }

  async function executeBatchStep(step, index) {
    if (!step || typeof step !== "object") {
      throw new TypeError(`Step #${index + 1} must be an object`);
    }
    const kind = String(step.kind ?? "").trim().toLowerCase();
    switch (kind) {
      case "window_action":
        return runWindowAction(step);
      case "get_window_state":
        return runGetWindowState(step);
      case "manage_windows": {
        const out = await runManageWindows(step);
        return { content: [{ type: "text", text: JSON.stringify(out, null, 2) }] };
      }
      case "launch_app": {
        const out = await runLaunchApp(step);
        return { content: [{ type: "text", text: JSON.stringify(out, null, 2) }] };
      }
      case "browser_open_tab":
        return runBrowserOpenTab(step);
      case "browser_tab_state":
        return runBrowserTabState(step);
      case "browser_tab_action":
        return runBrowserTabAction(step);
      case "browser_annotate":
        return runBrowserAnnotate(step);
      case "browser_manage": {
        const out = await runBrowserManage(step);
        return { content: [{ type: "text", text: JSON.stringify(out, null, 2) }] };
      }
      case "cursor_control": {
        const out = await runCursorControl(step);
        return { content: [{ type: "text", text: JSON.stringify(out, null, 2) }] };
      }
      default:
        throw new TypeError(
          `Step #${index + 1} has unsupported kind '${step.kind}'. Supported kinds: window_action, get_window_state, manage_windows, launch_app, browser_open_tab, browser_tab_state, browser_tab_action, browser_annotate, browser_manage, cursor_control`,
        );
    }
  }

  const tools = [
    {
      name: "get_state",
      description:
        "Inspect unified desktop state in one call: macOS permissions, displays, running/installed apps, open windows with bounds & IDs, browsers with open tabs, and active virtual cursors.",
      annotations: { readOnlyHint: true, destructiveHint: false, idempotentHint: true },
      inputSchema: {
        type: "object",
        properties: {
          include_all_apps: {
            type: "boolean",
            description: "Include all installed /Applications bundles in addition to running apps (default false).",
          },
        },
      },
      handler: async (args) => {
        let macError = null;
        const captureMacErr = (err) => {
          if (!macError) macError = err?.message || String(err);
          return null;
        };
        const [perms, apps, windows, browsers, macCursors, browserCursors] = await Promise.all([
          macBridge.checkPermissions().catch(captureMacErr),
          macBridge.listApps({ runningOnly: !args?.include_all_apps }).catch(captureMacErr),
          macBridge.listWindows({ includeMinimized: true }).catch(captureMacErr),
          browserManager.listBrowsersWithTabs(),
          macBridge.cursorControl({ action: "get_state" }).catch(() => ({ cursors: [] })),
          browserManager.getCursorStates().catch(() => ({ cursors: [] })),
        ]);
        return {
          permissions: {
            accessibility: Boolean(perms?.axTrusted),
            screenCapture: Boolean(perms?.screenCaptureAccess),
          },
          displays: perms?.displays ?? [],
          apps: apps ?? [],
          windows: windows ?? [],
          browsers,
          cursors: {
            mac: macCursors?.cursors ?? [],
            browser: browserCursors?.cursors ?? [],
          },
          ...(macError ? { macError } : {}),
        };
      },
    },

    {
      name: "list_apps",
      description: "List macOS applications (running apps and/or installed /Applications bundles).",
      annotations: { readOnlyHint: true, destructiveHint: false, idempotentHint: true },
      inputSchema: {
        type: "object",
        properties: {
          running_only: {
            type: "boolean",
            description: "Return only currently running applications.",
          },
        },
      },
      handler: async (args) => {
        const apps = await macBridge.listApps({ runningOnly: Boolean(args?.running_only) });
        return { apps };
      },
    },

    {
      name: "launch_app",
      description:
        "Launch one or multiple macOS applications by name, bundle ID, or .app path (background by default unless activate=true).",
      annotations: { readOnlyHint: false, destructiveHint: false, idempotentHint: true },
      inputSchema: {
        type: "object",
        properties: {
          app: {
            type: "string",
            description: "App name (e.g. 'Calculator', 'Notes'), bundle ID ('com.apple.Notes'), or path.",
          },
          apps: {
            type: "array",
            items: { type: "string" },
            description: "Multiple apps to launch concurrently.",
          },
          activate: {
            type: "boolean",
            description: "Bring launched app(s) to foreground (default false).",
          },
        },
      },
      handler: runLaunchApp,
    },

    {
      name: "list_windows",
      description: "List open macOS windows with IDs, owning apps, titles, bounds, and minimized/on-screen status.",
      annotations: { readOnlyHint: true, destructiveHint: false, idempotentHint: true },
      inputSchema: {
        type: "object",
        properties: {
          app: {
            type: "string",
            description: "Optional filter by app name or bundle ID.",
          },
          include_minimized: {
            type: "boolean",
            description: "Include minimized windows (default true).",
          },
        },
      },
      handler: async (args) => {
        const windows = await macBridge.listWindows({
          app: args?.app,
          includeMinimized: args?.include_minimized ?? true,
        });
        return { windows };
      },
    },

    {
      name: "manage_windows",
      description:
        "Arrange or manage multiple macOS windows in one call: apply layout presets (tile_left_right, tile_grid, quadrants, cascade, maximize, center, left_half, right_half, top_half, bottom_half) or batch set_bounds/move/resize/minimize/unminimize/raise/activate/close/hide_app/unhide_app/quit_app operations.",
      annotations: { readOnlyHint: false, destructiveHint: true, idempotentHint: false },
      inputSchema: {
        type: "object",
        properties: {
          layout: {
            type: "string",
            enum: [
              "tile_left_right",
              "tile_grid",
              "quadrants",
              "cascade",
              "maximize",
              "center",
              "left_half",
              "right_half",
              "top_half",
              "bottom_half",
            ],
            description: "Layout preset to apply to 'targets'.",
          },
          targets: {
            type: "array",
            items: {
              anyOf: [
                { type: "number" },
                { type: "string" },
                {
                  type: "object",
                  properties: {
                    window_id: { type: "number" },
                    app: { type: "string" },
                    window_title: { type: "string" },
                  },
                },
              ],
            },
            description: "Target window IDs, app names, or { window_id, app, window_title } selectors for 'layout'.",
          },
          display_index: {
            type: "number",
            description: "Display index for layout preset (0 = primary display).",
          },
          gap: {
            type: "number",
            description: "Pixel gap between tiled windows (default 8).",
          },
          activate: {
            type: "boolean",
            description: "Raise arranged windows after layout (default false).",
          },
          operations: {
            type: "array",
            description: "Explicit per-window management operations to execute in batch.",
            items: {
              type: "object",
              required: ["action"],
              properties: {
                window_id: { type: "number" },
                app: { type: "string" },
                window_title: { type: "string" },
                action: {
                  type: "string",
                  enum: [
                    "set_bounds",
                    "move",
                    "resize",
                    "minimize",
                    "unminimize",
                    "raise",
                    "activate",
                    "close",
                    "hide_app",
                    "unhide_app",
                    "quit_app",
                  ],
                },
                x: { type: "number" },
                y: { type: "number" },
                width: { type: "number" },
                height: { type: "number" },
              },
            },
          },
        },
      },
      handler: runManageWindows,
    },

    {
      name: "get_window_state",
      description:
        "Capture indexed Accessibility (AX) UI tree ([1], [2], ...) of any macOS window with 1:1 window-relative @(x,y WxH) coords, smart diffing, and optional JPEG screenshot (auto-launches in background when auto_launch=true; wireframe fallback composites cursor).",
      annotations: { readOnlyHint: true, destructiveHint: false, idempotentHint: false },
      inputSchema: {
        type: "object",
        properties: {
          window_id: { type: "number", description: "Target window ID from list_windows / get_state." },
          app: { type: "string", description: "App name or bundle ID (auto-launches in background if auto_launch=true)." },
          window_title: { type: "string", description: "Optional window title substring." },
          auto_launch: { type: "boolean", description: "Auto-launch app in background if not running (default true)." },
          include_screenshot: { type: "boolean", description: "Include isolated 1:1 point JPEG window screenshot (default false)." },
          include_cursor: { type: "boolean", description: "Composite live virtual cursor & highlight overlay into screenshot (default false)." },
          screenshot_only: { type: "boolean", description: "Return only screenshot (resets AX diff baseline)." },
          disable_diff: { type: "boolean", description: "Return full AX tree instead of diff." },
        },
      },
      handler: runGetWindowState,
    },

    {
      name: "window_action",
      description:
        "Act on a macOS window (click, hover, move, set_value, type_text, press_key, paste with clipboard restore, scroll, drag, select_text, perform_secondary_action) with 60fps virtual cursor feedback. AX element actions run in background without moving your cursor; occluded windows raise on coordinate fallback, and coordinate HID clicks/scrolls/drags briefly warp & restore the physical cursor.",
      annotations: { readOnlyHint: false, destructiveHint: true, idempotentHint: false },
      inputSchema: {
        type: "object",
        required: ["action"],
        properties: {
          window_id: { type: "number", description: "Target window ID." },
          app: { type: "string", description: "Target app name or bundle ID." },
          window_title: { type: "string", description: "Optional window title substring." },
          action: {
            type: "string",
            enum: [
              "click",
              "hover",
              "move",
              "set_value",
              "type_text",
              "press_key",
              "paste",
              "scroll",
              "drag",
              "select_text",
              "perform_secondary_action",
            ],
          },
          element_index: { type: "number", description: "Element index [N] from get_window_state (preferred)." },
          from_element_index: { type: "number", description: "Drag start element index [N]." },
          to_element_index: { type: "number", description: "Drag destination element index [N]." },
          x: { type: "number", description: "Window-relative X coordinate (matches 1:1 screenshot & AX @(x,y))." },
          y: { type: "number", description: "Window-relative Y coordinate (matches 1:1 screenshot & AX @(x,y))." },
          from_x: { type: "number", description: "Drag start window-relative X." },
          from_y: { type: "number", description: "Drag start window-relative Y." },
          to_x: { type: "number", description: "Drag end window-relative X." },
          to_y: { type: "number", description: "Drag end window-relative Y." },
          global_coordinates: { type: "boolean", description: "Interpret coords as global screen points instead of window-relative (default false)." },
          coordinate_only: { type: "boolean", description: "Force pure CGEvent coordinate dispatch on (x, y) click without AX hit-test fallback (default false)." },
          activate_window: { type: "boolean", description: "Activate target window before coordinate HID events (default false)." },
          show_cursor: { type: "boolean", description: "Animate virtual cursor & highlight overlay (default true)." },
          dispatch_move_event: { type: "boolean", description: "For hover/move: post background mouseMoved to app PID (default true)." },
          ripple: { type: "boolean", description: "Emit click ripple ring on hover/move (default false)." },
          mouse_button: { type: "string", enum: ["left", "right", "middle"] },
          click_count: { type: "number" },
          duration_ms: { type: "number", description: "Hold duration in ms." },
          value: { type: "string", description: "Value for set_value." },
          text: { type: "string", description: "Text for type_text, paste, or select_text." },
          key: { type: "string", description: "Key or chord ('Return', 'cmd+s', 'ctrl+shift+p') for press_key or modified click." },
          format: { type: "string", enum: ["text", "md", "html"], description: "Paste format: 'md' converts Markdown to HTML+RTF+plain text (default 'text')." },
          direction: { type: "string", enum: ["up", "down", "left", "right"], description: "Scroll direction." },
          pages: { type: "number", description: "Scroll distance in pages (default 1)." },
          prefix: { type: "string", description: "Disambiguating prefix for select_text." },
          suffix: { type: "string", description: "Disambiguating suffix for select_text." },
          selection_type: { type: "string", enum: ["text", "cursor_before", "cursor_after"] },
          secondary_action: { type: "string", description: "AX action name ('ShowMenu', 'Increment', 'Decrement', 'Expand', 'Collapse')." },
          wait_after_ms: { type: "number", description: "Optional settle delay in ms after executing the action (max 30000)." },
          return_state: {
            anyOf: [
              { type: "string", enum: ["diff", "summary", "none", "full"] },
              { type: "boolean" },
            ],
            description: "Post-action AX state mode: 'diff' | 'summary' | 'none' | 'full' (or boolean; defaults to 'summary' for mechanical actions, 'diff' for mutations).",
          },
          include_screenshot: { type: "boolean", description: "Include updated window screenshot (default false)." },
          include_cursor: { type: "boolean", description: "Include virtual cursor overlay in screenshot (default false)." },
        },
      },
      handler: runWindowAction,
    },

    {
      name: "browser_list",
      description: "List available browsers (Extension CDP, raw CDP, managed 'iab' Chromium, Safari/Chrome/Brave/Edge) and their open tabs.",
      annotations: { readOnlyHint: true, destructiveHint: false, idempotentHint: true },
      inputSchema: {
        type: "object",
        properties: {
          browser_id: {
            type: "string",
            description: "Optional filter by browser ID or name.",
          },
        },
      },
      handler: async (args) => {
        const browsers = await browserManager.listBrowsersWithTabs({ forceRefresh: true });
        if (args?.browser_id) {
          const q = String(args.browser_id).toLowerCase();
          return {
            browsers: browsers.filter(
              (b) => b.id.toLowerCase() === q || b.name.toLowerCase().includes(q),
            ),
          };
        }
        return { browsers };
      },
    },

    {
      name: "browser_open_tab",
      description:
        "Open one or multiple controllable browser tabs in background (Extension Chrome Tab Group when connected, or CDP / managed Chromium, or Safari via browser_id='safari') and return indexed DOM/AX trees.",
      annotations: { readOnlyHint: false, destructiveHint: false, idempotentHint: false },
      inputSchema: {
        type: "object",
        properties: {
          url: { type: "string", description: "URL to open in a new tab." },
          urls: {
            type: "array",
            items: { type: "string" },
            description: "Multiple URLs to open concurrently in separate tabs.",
          },
          browser_id: {
            type: "string",
            description:
              "Target browser ('default' prefers Extension -> CDP -> managed Chromium; 'brave'/'chrome'/'edge'/'arc' targets that browser; 'iab' forces background Chromium; 'safari' opens in Safari).",
          },
          visible: {
            type: "boolean",
            description: "If false on 'default'/'iab', runs headless; if true, opens visible window.",
          },
          active: {
            type: "boolean",
            description: "Bring new extension tab to foreground (default false so user's active tab stays undisturbed).",
          },
          window_id: {
            type: "number",
            description: "Optional Chrome windowId for the new tab.",
          },
          session_id: {
            type: "string",
            description: "Logical session ID for grouping agent tabs (default 'default').",
          },
          group_title: {
            type: "string",
            description: "Tab Group title for new extension tabs (default 'Antigravity').",
          },
          group_color: {
            type: "string",
            enum: ["grey", "blue", "red", "yellow", "green", "pink", "purple", "cyan", "orange"],
            description: "Tab Group color (default 'green').",
          },
          ungroup: {
            type: "boolean",
            description: "Do not place new extension tab into a Tab Group.",
          },
          return_state: {
            anyOf: [
              { type: "string", enum: ["diff", "summary", "none", "full"] },
              { type: "boolean" },
            ],
            description: "Initial indexed AX state mode for each opened tab ('diff' | 'summary' | 'none' | 'full' or boolean; default true).",
          },
          max_elements: { type: "number", description: "Optional max indexed AX elements per opened tab (default 300)." },
          include_screenshot: { type: "boolean", description: "Include initial live CDP JPEG screenshot(s) (default false)." },
          include_cursor: { type: "boolean", description: "Composite in-tab virtual cursor overlay in screenshot (default false)." },
        },
      },
      handler: runBrowserOpenTab,
    },

    {
      name: "browser_tab_state",
      description:
        "Inspect a browser tab's indexed DOM/AX tree ([1], [2], ... traversing same-origin iframes and open shadowRoot trees) and/or capture a live background JPEG screenshot via CDP (works even when minimized or occluded, zero Screen Recording permission needed).",
      annotations: { readOnlyHint: true, destructiveHint: false, idempotentHint: true },
      inputSchema: {
        type: "object",
        properties: {
          tab_id: { type: "string", description: "Tab ID (e.g. 'ext-tab-42', 'ext:chrome:42', 'tab-1', 'safari:w1:t1')." },
          tab_url: { type: "string", description: "Match an open controllable tab by URL." },
          browser_id: { type: "string", description: "Optional browser filter when matching by tab_url." },
          include_screenshot: { type: "boolean", description: "Include live CDP JPEG screenshot (default false)." },
          include_cursor: { type: "boolean", description: "Include in-tab virtual cursor & highlight overlay in screenshot (default false)." },
          include_annotations: { type: "boolean", description: "Preserve live browser_annotate drawings in screenshot (default false)." },
          screenshot_only: { type: "boolean", description: "Return only screenshot (resets AX diff baseline)." },
          disable_diff: { type: "boolean", description: "Return full DOM/AX tree instead of diff." },
          return_state: {
            anyOf: [
              { type: "string", enum: ["diff", "summary", "full"] },
              { type: "boolean" },
            ],
            description: "State output mode: 'diff' (default), 'summary', or 'full'.",
          },
          max_elements: { type: "number", description: "Optional max indexed AX elements to emit (default 300)." },
        },
      },
      handler: runBrowserTabState,
    },

    {
      name: "browser_tab_action",
      description:
        "Operate any browser tab in background via Extension CDP, raw CDP, or AppleEvents without stealing focus (with live in-tab virtual cursor & element highlight): click, hover, move, set_value, type_text, press_key, paste (text/md/html without OS clipboard), select_text, perform_secondary_action, scroll, drag, goto, back, forward, reload, close, evaluate, upload_files, wait_for_download, list_downloads, get_dialog, handle_dialog, get_console_logs, get_network_requests, get_network_body, get_cookies, set_cookies, clear_cookies, get_storage, set_storage, wait_for.",
      annotations: { readOnlyHint: false, destructiveHint: true, idempotentHint: false },
      inputSchema: {
        type: "object",
        required: ["action"],
        properties: {
          tab_id: { type: "string", description: "Tab ID (e.g. 'ext-tab-42', 'ext:chrome:42', 'tab-1', 'safari:w1:t1')." },
          tab_url: { type: "string", description: "Match an open tab by URL instead of tab_id." },
          browser_id: { type: "string", description: "Optional browser filter when matching by tab_url." },
          action: {
            type: "string",
            enum: [
              "click",
              "hover",
              "move",
              "set_value",
              "type_text",
              "press_key",
              "paste",
              "select_text",
              "perform_secondary_action",
              "scroll",
              "drag",
              "goto",
              "back",
              "forward",
              "reload",
              "close",
              "evaluate",
              "upload_files",
              "wait_for_download",
              "list_downloads",
              "get_dialog",
              "handle_dialog",
              "get_console_logs",
              "get_network_requests",
              "get_network_body",
              "get_cookies",
              "set_cookies",
              "clear_cookies",
              "get_storage",
              "set_storage",
              "wait_for",
            ],
          },
          element_index: {
            anyOf: [{ type: "number" }, { type: "string" }],
            description: "Element index [N] or cross-origin OOPIF target 'f1:12' from browser_tab_state.",
          },
          from_element_index: {
            anyOf: [{ type: "number" }, { type: "string" }],
            description: "Drag start element index [N] or 'f1:12'.",
          },
          to_element_index: {
            anyOf: [{ type: "number" }, { type: "string" }],
            description: "Drag end element index [N] or 'f1:12'.",
          },
          trigger_element_index: {
            anyOf: [{ type: "number" }, { type: "string" }],
            description: "For upload_files: file-chooser button element index [N] or 'f1:12'.",
          },
          click_element_index: {
            anyOf: [{ type: "number" }, { type: "string" }],
            description: "For wait_for_download: element index [N] or 'f1:12' to click.",
          },
          selector: { type: "string", description: "CSS selector, 'text=...', or 'role=...' target." },
          from_selector: { type: "string", description: "Drag start selector." },
          to_selector: { type: "string", description: "Drag end selector." },
          trigger_selector: { type: "string", description: "For upload_files: file-chooser button CSS/text selector." },
          click_selector: { type: "string", description: "For wait_for_download: CSS/text selector to click." },
          x: { type: "number", description: "Viewport X coordinate." },
          y: { type: "number", description: "Viewport Y coordinate." },
          from_x: { type: "number" },
          from_y: { type: "number" },
          to_x: { type: "number" },
          to_y: { type: "number" },
          show_cursor: { type: "boolean", description: "Animate in-tab virtual cursor & highlight (default true)." },
          dispatch_move_event: { type: "boolean", description: "For hover/move: dispatch mouseMoved (default true for hover, false for move)." },
          ripple: { type: "boolean", description: "Emit click ripple on hover/move (default false)." },
          mouse_button: { type: "string", enum: ["left", "right", "middle"] },
          click_count: { type: "number" },
          duration_ms: { type: "number" },
          value: { type: "string", description: "Value for set_value." },
          text: { type: "string", description: "Text for type_text, paste, or select_text." },
          key: { type: "string", description: "Key/chord ('Return', 'super+k', 'Tab') for press_key or modified click, OR storage key for get_storage." },
          format: { type: "string", enum: ["text", "md", "html"], description: "Paste format: 'md' converts Markdown to HTML+plain DataTransfer (default 'text')." },
          direction: { type: "string", enum: ["up", "down", "left", "right"] },
          pages: { type: "number" },
          prefix: { type: "string" },
          suffix: { type: "string" },
          selection_type: { type: "string", enum: ["text", "cursor_before", "cursor_after"] },
          secondary_action: { type: "string", description: "Secondary action ('ShowMenu', 'Expand', 'Collapse', 'Increment', 'Decrement')." },
          url: { type: "string", description: "URL for goto, wait_for_download, get_cookies, or clear_cookies." },
          urls: { type: "array", items: { type: "string" }, description: "URLs filter for get_cookies." },
          expression: { type: "string", description: "JS expression for action='evaluate'." },
          frame: { type: "string", description: "Optional cross-origin OOPIF frame alias (e.g. 'f1') for action='evaluate'." },
          files: { type: "array", items: { type: "string" }, description: "Local file paths for upload_files." },
          prefer_data_transfer: { type: "boolean", description: "For upload_files: force in-page DataTransfer File fallback." },
          accept: { type: "boolean", description: "For handle_dialog: accept/OK (true) or dismiss (false), default true." },
          prompt_text: { type: "string", description: "For handle_dialog: text for window.prompt()." },
          level: { type: "string", description: "For get_console_logs: level filter ('log', 'warn', 'error', 'info', 'debug')." },
          url_filter: { type: "string", description: "For get_network_requests: case-insensitive URL substring." },
          method: { type: "string", description: "For get_network_requests: HTTP method filter ('GET', 'POST')." },
          status: { type: "number", description: "For get_network_requests: HTTP status code filter." },
          request_id: { type: "string", description: "For get_network_body: requestId from get_network_requests." },
          domain: { type: "string", description: "Cookie domain filter for get_cookies / clear_cookies." },
          name: { type: "string", description: "Cookie name filter for get_cookies / clear_cookies." },
          cookies: {
            type: "array",
            description: "Cookies ({ name, value, url?, domain?, path?, secure?, httpOnly?, sameSite?, expires? }) for set_cookies.",
            items: { type: "object", additionalProperties: true },
          },
          all_browser: { type: "boolean", description: "For clear_cookies on non-extension CDP: clear all cookies." },
          storage_type: { type: "string", enum: ["local", "session"], description: "For get_storage / set_storage: 'local' or 'session' (default 'local')." },
          entries: { type: "object", additionalProperties: true, description: "Key-value map to write for set_storage." },
          remove_keys: { type: "array", items: { type: "string" }, description: "Keys to remove for set_storage." },
          clear: { type: "boolean", description: "Clear buffer/storage for get_console_logs, get_network_requests, or set_storage." },
          limit: { type: "number", description: "Max entries for list_downloads, get_console_logs, or get_network_requests." },
          state: {
            type: "string",
            enum: ["visible", "hidden", "attached", "detached"],
            description: "For wait_for: target element state predicate.",
          },
          text_gone: { type: "string", description: "For wait_for: wait until substring disappears from page text." },
          url_contains: { type: "string", description: "For wait_for: wait until location.href contains substring." },
          network_idle_ms: { type: "number", description: "For wait_for: wait until no inflight network requests for N ms." },
          timeout_ms: { type: "number", description: "Timeout in ms for wait_for, upload_files, or wait_for_download." },
          wait_after_ms: { type: "number", description: "Optional settle delay in ms after executing the action (max 30000)." },
          max_elements: { type: "number", description: "Optional max indexed AX elements in post-action state (default 300)." },
          return_state: {
            anyOf: [
              { type: "string", enum: ["diff", "summary", "none", "full"] },
              { type: "boolean" },
            ],
            description: "Post-action AX state mode: 'diff' | 'summary' | 'none' | 'full' (or boolean; defaults to 'summary' for scroll/hover/wait_for/press_key, 'diff' for state mutations, 'none' for queries).",
          },
          include_screenshot: { type: "boolean", description: "Include updated live screenshot (default false)." },
          include_cursor: { type: "boolean", description: "Include virtual cursor overlay in screenshot (default false)." },
          include_annotations: { type: "boolean", description: "Preserve live browser_annotate drawings in screenshot (default false)." },
        },
      },
      handler: runBrowserTabAction,
    },

    {
      name: "browser_annotate",
      description:
        "Render non-blocking visual coaching annotations directly on a live browser tab (spotlight, curved Bezier arrow, box, circle, underline, freehand path, callout pin, interactive tour, batch items[], or clear) without mutating page state or blocking user clicks. Prefer this whenever showing where something is, guiding the user, or highlighting/drawing on a page.",
      annotations: { readOnlyHint: true, destructiveHint: false, idempotentHint: false },
      inputSchema: {
        type: "object",
        properties: {
          tab_id: { type: "string", description: "Tab ID (e.g. 'ext-tab-42', 'ext:chrome:42', 'tab-1', 'safari:w1:t1')." },
          tab_url: { type: "string", description: "Match an open controllable tab by URL instead of tab_id." },
          browser_id: { type: "string", description: "Optional browser filter when matching by tab_url." },
          action: {
            type: "string",
            enum: ["spotlight", "arrow", "box", "circle", "underline", "freehand", "callout", "tour", "clear"],
            description: "Annotation primitive to render (optional when 'items' is provided).",
          },
          items: {
            type: "array",
            description:
              "Batch multiple annotation primitives in one call; each item accepts 'action' (or 'kind'/'type') plus target/style fields.",
            items: {
              type: "object",
              properties: {
                action: {
                  type: "string",
                  enum: ["spotlight", "arrow", "box", "circle", "underline", "freehand", "callout", "tour", "clear"],
                },
                id: { type: "string" },
                element_index: { anyOf: [{ type: "number" }, { type: "string" }] },
                selector: { type: "string" },
                text: { type: "string" },
                label: { type: "string" },
                detail: { type: "string" },
                badge: { anyOf: [{ type: "string" }, { type: "number" }] },
                color: { type: "string", enum: ["emerald", "amber", "terracotta", "slate"] },
                dismiss_on: { type: "string", enum: ["auto", "action", "click_outside", "manual"] },
              },
              additionalProperties: true,
            },
          },
          element_index: {
            anyOf: [{ type: "number" }, { type: "string" }],
            description: "Target element index [N] or cross-origin OOPIF target 'f1:12' from browser_tab_state.",
          },
          selector: { type: "string", description: "CSS selector, 'text=...', or 'role=...' target." },
          text: { type: "string", description: "Plain text substring fallback target on the page." },
          region: {
            type: "object",
            description: "Explicit viewport (or normalized 0..1) rectangle target.",
            properties: {
              x: { type: "number" },
              y: { type: "number" },
              width: { type: "number" },
              height: { type: "number" },
              normalized: { type: "boolean" },
            },
          },
          x: { type: "number", description: "Viewport (or normalized 0..1) X coordinate." },
          y: { type: "number", description: "Viewport (or normalized 0..1) Y coordinate." },
          normalized: {
            type: "boolean",
            description: "Interpret coordinates/points/region as normalized 0..1 viewport ratios (auto-detected when all values are in [0,1]).",
          },
          from: {
            description: "For action='arrow': start anchor (element/selector/region/point object, [x, y], or selector string; auto-placed if omitted).",
            anyOf: [
              {
                type: "object",
                properties: {
                  element_index: { anyOf: [{ type: "number" }, { type: "string" }] },
                  selector: { type: "string" },
                  text: { type: "string" },
                  region: { type: "object", additionalProperties: true },
                  x: { type: "number" },
                  y: { type: "number" },
                  side: { type: "string", enum: ["top", "right", "bottom", "left", "center", "auto"] },
                  normalized: { type: "boolean" },
                },
                additionalProperties: true,
              },
              { type: "array", items: { type: "number" } },
              { type: "string" },
            ],
          },
          to: {
            description: "For action='arrow': end anchor (element/selector/region/point object, [x, y], or selector string; falls back to target).",
            anyOf: [
              {
                type: "object",
                properties: {
                  element_index: { anyOf: [{ type: "number" }, { type: "string" }] },
                  selector: { type: "string" },
                  text: { type: "string" },
                  region: { type: "object", additionalProperties: true },
                  x: { type: "number" },
                  y: { type: "number" },
                  side: { type: "string", enum: ["top", "right", "bottom", "left", "center", "auto"] },
                  normalized: { type: "boolean" },
                },
                additionalProperties: true,
              },
              { type: "array", items: { type: "number" } },
              { type: "string" },
            ],
          },
          curvature: { type: "number", description: "For action='arrow': Bezier curvature (-1 to 1, default 0.26)." },
          points: {
            type: "array",
            description: "For action='freehand': ordered viewport or normalized 0..1 points ([x, y] or { x, y }, min 2).",
            items: {
              anyOf: [
                { type: "array", items: { type: "number" } },
                {
                  type: "object",
                  properties: { x: { type: "number" }, y: { type: "number" } },
                },
              ],
            },
          },
          closed: { type: "boolean", description: "For action='freehand': close path into a loop (default false)." },
          stroke_width: { type: "number", description: "For action='freehand': stroke width in px (2-8, default 3)." },
          label: { type: "string", description: "Short editorial callout title or arrow label." },
          detail: { type: "string", description: "Optional concise coaching explanation shown below 'label'." },
          badge: {
            anyOf: [{ type: "string" }, { type: "number" }],
            description: "Optional numbered or short step badge (e.g. '1', 'Step 2').",
          },
          color: {
            type: "string",
            enum: ["emerald", "amber", "terracotta", "slate"],
            description: "Semantic highlight color palette (default 'emerald').",
          },
          dim: {
            type: "boolean",
            description: "Apply a soft feathered scrim cutout around spotlight targets (default false).",
          },
          scroll_into_view: {
            type: "boolean",
            description: "Smoothly scroll offscreen element targets into view before drawing (default true).",
          },
          steps: {
            type: "array",
            description: "For action='tour': ordered spatial walkthrough steps.",
            items: {
              type: "object",
              properties: {
                id: { type: "string" },
                target: { anyOf: [{ type: "object", additionalProperties: true }, { type: "string" }] },
                element_index: { anyOf: [{ type: "number" }, { type: "string" }] },
                selector: { type: "string" },
                text: { type: "string" },
                region: { type: "object", additionalProperties: true },
                label: { type: "string" },
                detail: { type: "string" },
                badge: { anyOf: [{ type: "string" }, { type: "number" }] },
                arrow: { anyOf: [{ type: "boolean" }, { type: "object", additionalProperties: true }] },
                dim: { type: "boolean" },
                color: { type: "string", enum: ["emerald", "amber", "terracotta", "slate"] },
                scroll_into_view: { type: "boolean" },
                dismiss_on: { type: "string", enum: ["auto", "action", "click_outside", "manual"] },
              },
              additionalProperties: true,
            },
          },
          start_index: { type: "number", description: "For action='tour': starting 0-based step index (default 0)." },
          advance_on_click: {
            type: "boolean",
            description: "For action='tour': passively advance when the user activates the spotlighted target (defaults to true unless false or dismiss_on='manual'; never blocks clicks).",
          },
          dismiss_on: {
            type: "string",
            enum: ["auto", "action", "click_outside", "manual"],
            description:
              "Dismissal lifecycle: 'auto' (default — interactive controls & tour steps auto-resolve on user action; passive notes dismiss on outside click), 'action', 'click_outside', or 'manual'.",
          },
          id: { type: "string", description: "Optional annotation ID to update in-place or remove via action='clear'." },
          clear_existing: {
            type: "boolean",
            description: "Clear existing annotations on the tab before rendering new ones (default false).",
          },
          ttl_ms: {
            type: "number",
            description: "Optional auto-dismiss timeout in ms (0 = stay until cleared or Esc).",
          },
          include_screenshot: {
            type: "boolean",
            description: "Capture a live JPEG screenshot with annotations visible (include_annotations=true) to visually verify drawings (default false).",
          },
          include_cursor: {
            type: "boolean",
            description: "Include virtual cursor overlay when include_screenshot=true (default false).",
          },
        },
      },
      handler: runBrowserAnnotate,
    },

    {
      name: "browser_manage",
      description:
        "Manage browser sessions, Chrome Tab Groups, tab ownership, history, and bookmarks via Antigravity Extension: status, list_tab_groups, create_tab_group, group_tabs, update_tab_group, name_session, ungroup_tabs, claim_tab (in-place without moving user's tab), mark_tab ('deliverable' | 'handoff' | 'scratch'), finalize_session (closes scratch tabs + detaches debuggers), search_history, list_bookmarks, create_bookmark.",
      annotations: { readOnlyHint: false, destructiveHint: true, idempotentHint: false },
      inputSchema: {
        type: "object",
        properties: {
          action: {
            type: "string",
            enum: [
              "status",
              "list_tab_groups",
              "create_tab_group",
              "group_tabs",
              "update_tab_group",
              "name_session",
              "ungroup_tabs",
              "claim_tab",
              "mark_tab",
              "finalize_session",
              "search_history",
              "list_bookmarks",
              "create_bookmark",
            ],
            description: "Management operation (default 'status').",
          },
          browser_id: { type: "string", description: "Target extension browser ID or brand (e.g. 'brave', 'chrome', 'ext-brave')." },
          session_id: { type: "string", description: "Agent session ID (default 'default')." },
          tab_id: { type: "string", description: "Single tab ID ('ext-tab-42', 'tab-1', or Chrome tabId) for claim_tab / mark_tab / group_tabs." },
          tab_ids: {
            type: "array",
            items: { anyOf: [{ type: "string" }, { type: "number" }] },
            description: "Tab IDs (['ext-tab-42', 'tab-1'] or Chrome tabIds) for create_tab_group / group_tabs / ungroup_tabs.",
          },
          group_id: { type: "number", description: "Chrome Tab Group ID for group_tabs or update_tab_group." },
          window_id: { type: "number", description: "Optional Chrome windowId filter/target." },
          title: { type: "string", description: "Title for Tab Group or bookmark." },
          name: { type: "string", description: "Session / Tab Group name for name_session or group_tabs." },
          color: {
            type: "string",
            enum: ["grey", "blue", "red", "yellow", "green", "pink", "purple", "cyan", "orange"],
            description: "Tab Group color.",
          },
          collapsed: { type: "boolean", description: "Collapse or expand the Tab Group." },
          status: {
            type: "string",
            enum: ["deliverable", "handoff", "scratch"],
            description: "Tab lifecycle status for action='mark_tab'.",
          },
          activate: { type: "boolean", description: "For mark_tab status='handoff': focus tab for user (default true)." },
          close_scratch_tabs: { type: "boolean", description: "For finalize_session: close unmarked agent-created scratch tabs (default true)." },
          detach_all: { type: "boolean", description: "For finalize_session: detach debugger from all attached tabs across sessions." },
          query: { type: "string", description: "Search query for search_history or list_bookmarks." },
          url: { type: "string", description: "Bookmark URL for create_bookmark." },
          parent_id: { type: "string", description: "Optional parent bookmark folder ID for create_bookmark." },
          max_results: { type: "number", description: "Max results for search_history (default 25)." },
          count: { type: "number", description: "Max recent bookmarks when query omitted (default 25)." },
        },
      },
      handler: runBrowserManage,
    },

    {
      name: "cursor_control",
      description:
        "Inspect, move, hover, highlight, hide, clear, or configure visual cursor & bounding-box overlays on macOS windows (60fps AppKit) and browser tabs (ShadowRoot CSS).",
      annotations: { readOnlyHint: false, destructiveHint: false, idempotentHint: true },
      inputSchema: {
        type: "object",
        properties: {
          action: {
            type: "string",
            enum: ["get_state", "move", "hover", "highlight", "hide", "clear_all", "configure"],
            description: "Cursor operation (default 'get_state').",
          },
          window_id: { type: "number", description: "Target macOS window ID." },
          app: { type: "string", description: "Target macOS app name or bundle ID." },
          window_title: { type: "string", description: "Target macOS window title substring." },
          tab_id: { type: "string", description: "Target browser tab ID (e.g. 'ext-tab-42', 'tab-1')." },
          tab_url: { type: "string", description: "Target browser tab URL match." },
          element_index: { type: "number", description: "Element index [N] to glide to or highlight." },
          selector: { type: "string", description: "CSS or 'text=...' selector for a browser tab." },
          x: { type: "number", description: "Window-relative (or viewport) X coordinate." },
          y: { type: "number", description: "Window-relative (or viewport) Y coordinate." },
          width: { type: "number", description: "Optional highlight width when specifying (x, y)." },
          height: { type: "number", description: "Optional highlight height when specifying (x, y)." },
          global_coordinates: { type: "boolean", description: "Interpret macOS (x, y) as global screen coordinates." },
          ripple: { type: "boolean", description: "Emit expanding ripple ring at target." },
          dispatch_move_event: { type: "boolean", description: "Post background mouseMoved event to target." },
          enabled: { type: "boolean", description: "For configure: enable/disable virtual cursor overlays." },
          idle_timeout_ms: { type: "number", description: "For configure: idle auto-fade timeout ms (400-30000, default 8000)." },
          glide_enabled: { type: "boolean", description: "For configure: enable smooth glide animations." },
        },
      },
      handler: runCursorControl,
    },

    {
      name: "batch_execute",
      description:
        "Execute multiple operations across macOS windows, layouts, app launches, virtual cursors, and browser tabs in ONE call (parallel by default).",
      annotations: { readOnlyHint: false, destructiveHint: true, idempotentHint: false },
      inputSchema: {
        type: "object",
        properties: {
          parallel: {
            type: "boolean",
            description: "Run all steps concurrently via Promise.allSettled (default true); false for sequential.",
          },
          stop_on_error: {
            type: "boolean",
            description: "When parallel=false, stop on first step failure (default false).",
          },
          steps: {
            type: "array",
            description:
              "Steps to execute. Each item sets 'kind' plus that tool's arguments.",
            items: {
              type: "object",
              required: ["kind"],
              properties: {
                kind: {
                  type: "string",
                  enum: [
                    "window_action",
                    "get_window_state",
                    "manage_windows",
                    "launch_app",
                    "browser_open_tab",
                    "browser_tab_state",
                    "browser_tab_action",
                    "browser_annotate",
                    "browser_manage",
                    "cursor_control",
                  ],
                },
              },
              additionalProperties: true,
            },
          },
          actions: {
            type: "array",
            description: "Fallback alias for 'steps' (same item shape).",
            items: {
              type: "object",
              required: ["kind"],
              properties: {
                kind: {
                  type: "string",
                  enum: [
                    "window_action",
                    "get_window_state",
                    "manage_windows",
                    "launch_app",
                    "browser_open_tab",
                    "browser_tab_state",
                    "browser_tab_action",
                    "browser_annotate",
                    "browser_manage",
                    "cursor_control",
                  ],
                },
              },
              additionalProperties: true,
            },
          },
        },
      },
      handler: async (args) => {
        const steps = Array.isArray(args?.steps)
          ? args.steps
          : Array.isArray(args?.actions)
            ? args.actions
            : null;
        if (!Array.isArray(steps) || steps.length === 0) {
          throw new TypeError("batch_execute requires a non-empty 'steps' (or 'actions') array");
        }
        const parallel = args?.parallel ?? true;
        const stopOnError = Boolean(args?.stop_on_error);
        const combinedContent = [];
        let errorCount = 0;

        if (parallel) {
          const settled = await Promise.allSettled(steps.map((step, i) => executeBatchStep(step, i)));
          settled.forEach((res, i) => {
            if (res.status === "fulfilled") {
              combinedContent.push({ type: "text", text: `--- [Step ${i + 1}: ${steps[i]?.kind} OK] ---` });
              for (const item of res.value.content ?? []) {
                combinedContent.push(item);
              }
            } else {
              errorCount++;
              combinedContent.push({
                type: "text",
                text: `--- [Step ${i + 1}: ${steps[i]?.kind} ERROR] ---\n${res.reason?.message || String(res.reason)}`,
              });
            }
          });
        } else {
          for (let i = 0; i < steps.length; i++) {
            try {
              const val = await executeBatchStep(steps[i], i);
              combinedContent.push({ type: "text", text: `--- [Step ${i + 1}: ${steps[i]?.kind} OK] ---` });
              for (const item of val.content ?? []) {
                combinedContent.push(item);
              }
            } catch (err) {
              errorCount++;
              combinedContent.push({
                type: "text",
                text: `--- [Step ${i + 1}: ${steps[i]?.kind} ERROR] ---\n${err?.message || String(err)}`,
              });
              if (stopOnError) break;
            }
          }
        }

        return {
          isError: errorCount === steps.length,
          content: combinedContent,
        };
      },
    },

    {
      name: "js",
      description:
        "Persistent Codex-parity JS REPL (cua_repl). Top-level bindings persist; first cua.getState()/getApp()/getTab()/getBrowser() emits inline API quickstart. Exposes cua (Playwright-parity locator(), turnEnded(), windows, tabs), sky, agent.browsers, and nodeRepl (emitImage, emitMarkdown, write, cwd, withSuspendedTimeout).",
      annotations: { readOnlyHint: false, destructiveHint: true, idempotentHint: false },
      inputSchema: {
        type: "object",
        required: ["code"],
        properties: {
          code: {
            type: "string",
            description: "Top-level async JS statements for persistent cua_repl.",
          },
          timeout_ms: {
            type: "number",
            description: "Execution timeout ms (default 45000).",
          },
        },
      },
      handler: async (args) => {
        const blocks = await repl.execute(args?.code, args?.timeout_ms ?? 45000);
        return { content: blocks };
      },
    },

    {
      name: "js_reset",
      description: "Reset persistent cua_repl context (`js`) and cached AX diff baselines.",
      annotations: { readOnlyHint: false, destructiveHint: false, idempotentHint: true },
      inputSchema: {
        type: "object",
        properties: {},
      },
      handler: async () => {
        repl.reset();
        return "Reset cua_repl JavaScript VM context and diff baselines.";
      },
    },

    {
      name: "permissions",
      description: "Check or request macOS Accessibility & Screen Recording TCC permissions (and displaySleepPrevented status).",
      annotations: { readOnlyHint: false, destructiveHint: false, idempotentHint: true },
      inputSchema: {
        type: "object",
        properties: {
          request: {
            type: "boolean",
            description: "Trigger macOS permission prompts for missing permissions.",
          },
          prompt_accessibility: {
            type: "boolean",
            description: "Prompt Accessibility when request=true (default true).",
          },
          prompt_screen_capture: {
            type: "boolean",
            description: "Prompt Screen Recording when request=true (default false).",
          },
        },
      },
      handler: async (args) => {
        if (args?.request) {
          return macBridge.requestPermissions({
            promptAX: args.prompt_accessibility ?? true,
            promptScreenCapture: args.prompt_screen_capture ?? false,
          });
        }
        return macBridge.checkPermissions();
      },
    },
  ];

  const mcp = new MCPStdioServer({
    name: "computer-use",
    version: "3.0.0",
    instructions: SERVER_INSTRUCTIONS,
    tools,
    input,
    output,
    onClose: async () => {
      macBridge.close();
      browserManager.closeAll();
    },
  });

  return { mcp, macBridge, browserManager, repl, diffTracker };
}

// Run stdio server when invoked directly as an executable/script
const isMain = (() => {
  if (!process.argv[1]) return false;
  try {
    const realEntry = fs.realpathSync(process.argv[1]);
    const realSelf = fs.realpathSync(new URL(import.meta.url));
    return realEntry === realSelf;
  } catch {
    return import.meta.url === pathToFileURL(process.argv[1]).href;
  }
})();

if (isMain) {
  registerProcessErrorHandlers(process.stderr);
  const { mcp } = createComputerUseServer({ enableMacBridgeServer: true });
  const cleanExit = () => {
    void mcp.shutdown().finally(() => process.exit(0));
  };
  process.on("SIGINT", cleanExit);
  process.on("SIGTERM", cleanExit);
  mcp.start();
}
