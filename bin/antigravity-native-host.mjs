#!/usr/bin/env node
import { execFile, spawn } from "node:child_process";
import fs from "node:fs";
import net from "node:net";
import os from "node:os";
import path from "node:path";
import readline from "node:readline";
import { fileURLToPath } from "node:url";
import { assertSafeUploadPath } from "../src/safety-policy.mjs";

const MAX_FRAME_BYTES = 32 * 1024 * 1024; // 32 MiB
const SOCK_DIR = process.env.AG_BRIDGE_SOCK_DIR || "/tmp/antigravity-browser-bridge";
const SOCK_PATH = path.join(SOCK_DIR, `bridge-${process.pid}.sock`);

const HOME_DIR = os.homedir();
const ACP_APP_DATA_DIR = process.env.AG_ACP_APP_DATA_DIR || "";
const DEFAULT_ACP_CWD =
  process.env.AG_ACP_DEFAULT_CWD || path.join(HOME_DIR, ".gemini", "antigravity", "scratch");
const CHROME_SESSIONS_FILE =
  process.env.AG_CHROME_SESSIONS_FILE ||
  path.join(HOME_DIR, ".gemini", "antigravity", "chrome-sidepanel-sessions.json");

const FALLBACK_MODELS = [
  { modelId: "gemini-4-neon-high", name: "Gemini 4 Neon (High)" },
  { modelId: "gemini-4-neon-xhigh", name: "Gemini 4 Neon (XHigh)" },
  { modelId: "gemini-4-neon-medium", name: "Gemini 4 Neon (Medium)" },
  { modelId: "gemini-4-neon-low", name: "Gemini 4 Neon (Low)" },
  { modelId: "gemini-4-carbon-medium", name: "Gemini 4 Carbon (Medium)" },
  { modelId: "gemini-4-carbon-high", name: "Gemini 4 Carbon (High)" },
  { modelId: "gemini-4-carbon-low", name: "Gemini 4 Carbon (Low)" },
  { modelId: "gemini-4-argon-medium", name: "Gemini 4 Argon (Medium)" },
  { modelId: "gemini-4-argon-high", name: "Gemini 4 Argon (High)" },
  { modelId: "gemini-4-argon-low", name: "Gemini 4 Argon (Low)" },
  { modelId: "gemini-4-hydrogen-high", name: "Gemini 4 Hydrogen (High)" },
  { modelId: "gemini-4-hydrogen-xhigh", name: "Gemini 4 Hydrogen (XHigh)" },
  { modelId: "gemini-4-hydrogen-medium", name: "Gemini 4 Hydrogen (Medium)" },
  { modelId: "gemini-4-hydrogen-low", name: "Gemini 4 Hydrogen (Low)" },
  { modelId: "gemini-pro-orchestrator-neon", name: "Orchestrator (Neon)" },
  { modelId: "gemini-pro-orchestrator", name: "Orchestrator (Carbon)" },
  { modelId: "gemini-pro-orchestrator-argon", name: "Orchestrator (Argon)" },
  { modelId: "gemini-3.8-flash-high", name: "Gemini 3.8 Flash (High)" },
  { modelId: "gemini-3.8-flash-medium", name: "Gemini 3.8 Flash (Medium)" },
  { modelId: "gemini-3.8-flash-low", name: "Gemini 3.8 Flash (Low)" },
  { modelId: "claude-sonnet-4-6", name: "Claude Sonnet 4.6 (Thinking)" },
  { modelId: "claude-opus-4-6-thinking", name: "Claude Opus 4.6 (Thinking)" },
  { modelId: "gpt-oss-120b-medium", name: "GPT-OSS 120B (Medium)" },
];

function parseCliModelsOutput(stdout) {
  if (!stdout || typeof stdout !== "string") return [];
  const cleanAnsi = stdout.replace(/\x1b\[[0-9;]*[A-Za-z]/g, "");
  const parsed = [];
  const seen = new Set();
  for (const rawLine of cleanAnsi.split(/\n/)) {
    const segments = rawLine
      .split(/\r/)
      .map((s) => s.trim())
      .filter(Boolean);
    if (segments.length === 0) continue;
    const line = segments[segments.length - 1];
    if (
      !line ||
      /^available models/i.test(line) ||
      /fetching available models/i.test(line) ||
      line.startsWith("-") ||
      line.startsWith("=")
    ) {
      continue;
    }
    const m = /^([a-z0-9][a-z0-9._-]*)(?:(?:\t+|\s{2,})(.+?)|\s+\((.+)\)|\s+-\s+(.+))?$/i.exec(line);
    if (m) {
      const id = m[1].trim();
      const label = (m[2] || m[3] || m[4] || id).trim();
      if (id && !seen.has(id)) {
        seen.add(id);
        parsed.push({ modelId: id, name: label });
      }
    }
  }
  return parsed;
}

const FALLBACK_MODES = [
  { id: "auto", name: "Auto", description: "Antigravity native auto-approval for safe actions." },
  { id: "default", name: "Ask", description: "Ask before running commands, tools, or edits." },
  { id: "accept-edits", name: "Accept Edits", description: "Approve workspace edits automatically." },
  { id: "plan", name: "Plan", description: "Plan step-by-step before executing." },
];

class LengthPrefixedFrameParser {
  constructor(onMessage, onError) {
    this.buf = Buffer.alloc(0);
    this.onMessage = onMessage;
    this.onError = onError;
  }

  push(chunk) {
    if (!chunk || chunk.length === 0) return;
    this.buf = this.buf.length === 0 ? chunk : Buffer.concat([this.buf, chunk]);
    while (this.buf.length >= 4) {
      const frameLen = this.buf.readUInt32LE(0);
      if (frameLen > MAX_FRAME_BYTES) {
        this.buf = Buffer.alloc(0);
        this.onError?.(new Error(`Frame length ${frameLen} exceeds 32 MiB limit`));
        return;
      }
      if (this.buf.length < 4 + frameLen) {
        break;
      }
      const jsonSlice = this.buf.subarray(4, 4 + frameLen);
      this.buf = this.buf.subarray(4 + frameLen);
      let parsed;
      try {
        parsed = JSON.parse(jsonSlice.toString("utf8"));
      } catch (err) {
        this.onError?.(err);
        continue;
      }
      this.onMessage(parsed);
    }
  }
}

function encodeFrame(obj) {
  const payload = Buffer.from(JSON.stringify(obj), "utf8");
  if (payload.length > MAX_FRAME_BYTES) {
    throw new Error(`Outbound frame length ${payload.length} exceeds 32 MiB limit`);
  }
  const header = Buffer.allocUnsafe(4);
  header.writeUInt32LE(payload.length, 0);
  return Buffer.concat([header, payload]);
}

function buildEnrichedPath() {
  const dirs = [
    path.dirname(process.execPath),
    path.join(HOME_DIR, ".local", "bin"),
    path.join(HOME_DIR, ".antigravity", "bin"),
    "/opt/homebrew/bin",
    "/usr/local/bin",
    ...(process.env.PATH ? process.env.PATH.split(path.delimiter) : []),
    "/usr/bin",
    "/bin",
    "/usr/sbin",
    "/sbin",
  ];
  const seen = new Set();
  const out = [];
  for (const d of dirs) {
    if (d && !seen.has(d)) {
      seen.add(d);
      out.push(d);
    }
  }
  return out.join(path.delimiter);
}

function discoverAgyBinary() {
  if (process.env.AGY_BIN) {
    if (process.env.AGY_BIN === "__NONE__") return null;
    if (fs.existsSync(process.env.AGY_BIN)) return process.env.AGY_BIN;
  }
  const candidates = [
    path.join(HOME_DIR, ".local", "bin", "agy"),
    path.join(HOME_DIR, ".antigravity", "bin", "agy"),
    "/opt/homebrew/bin/agy",
    "/usr/local/bin/agy",
    "/Applications/Antigravity.app/Contents/Resources/app/bin/agy",
    path.join(HOME_DIR, "Applications", "Antigravity.app", "Contents", "Resources", "app", "bin", "agy"),
  ];
  for (const p of buildEnrichedPath().split(path.delimiter)) {
    if (p) candidates.push(path.join(p, "agy"));
  }
  for (const bin of candidates) {
    try {
      fs.accessSync(bin, fs.constants.X_OK);
      return bin;
    } catch {}
  }
  return null;
}

function detectDesktopAppPath() {
  const candidates = [
    "/Applications/Antigravity.app",
    path.join(HOME_DIR, "Applications", "Antigravity.app"),
    "/Applications/Antigravity IDE.app",
    path.join(HOME_DIR, "Applications", "Antigravity IDE.app"),
  ];
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  return null;
}

function getCandidateSessionStoreDirs() {
  const dirs = [];
  const registryBase = path.dirname(CHROME_SESSIONS_FILE);
  if (registryBase) dirs.push(registryBase);
  if (!process.env.AG_CHROME_SESSIONS_FILE) {
    const acpStoreDir = ACP_APP_DATA_DIR
      ? path.isAbsolute(ACP_APP_DATA_DIR)
        ? ACP_APP_DATA_DIR
        : path.join(HOME_DIR, ".gemini", ACP_APP_DATA_DIR)
      : path.join(HOME_DIR, ".gemini", "antigravity-cli");
    if (acpStoreDir && !dirs.includes(acpStoreDir)) {
      dirs.push(acpStoreDir);
    }
  }
  return dirs;
}

function pruneOrphanChromeSessionIds(idsSet, { preserveIds = null } = {}) {
  const storeDirs = getCandidateSessionStoreDirs();
  let anyConvDirExists = false;
  for (const dir of storeDirs) {
    try {
      const convDir = path.join(dir, "conversations");
      if (fs.existsSync(convDir) && fs.statSync(convDir).isDirectory()) {
        anyConvDirExists = true;
        break;
      }
    } catch {}
  }
  if (!anyConvDirExists) {
    return { ids: new Set(idsSet), prunedCount: 0 };
  }

  const kept = new Set();
  let prunedCount = 0;
  for (const rawId of idsSet) {
    const id = typeof rawId === "string" ? rawId.trim() : "";
    if (!id) continue;
    if (preserveIds && preserveIds.has(id)) {
      kept.add(id);
      continue;
    }
    if (id === "." || id === ".." || /[/\\]/.test(id)) {
      prunedCount += 1;
      continue;
    }
    let found = false;
    for (const dir of storeDirs) {
      if (
        fs.existsSync(path.join(dir, "conversations", `${id}.db`)) ||
        fs.existsSync(path.join(dir, "brain", id))
      ) {
        found = true;
        break;
      }
    }
    if (found) {
      kept.add(id);
    } else {
      prunedCount += 1;
    }
  }
  return { ids: kept, prunedCount };
}

function loadChromeSessionRegistry({ preserveIds = null } = {}) {
  const ids = new Set();
  try {
    if (fs.existsSync(CHROME_SESSIONS_FILE)) {
      const raw = JSON.parse(fs.readFileSync(CHROME_SESSIONS_FILE, "utf8"));
      if (Array.isArray(raw?.sessionIds)) {
        for (const id of raw.sessionIds) {
          if (typeof id === "string" && id.trim()) ids.add(id.trim());
        }
      }
    }
  } catch {}
  const { ids: cleaned, prunedCount } = pruneOrphanChromeSessionIds(ids, { preserveIds });
  if (prunedCount > 0) {
    saveChromeSessionRegistry(cleaned, { preserveIds, skipPrune: true });
  }
  return cleaned;
}

const MAX_CHROME_SESSION_IDS = 250;

function saveChromeSessionRegistry(idsSet, { preserveIds = null, skipPrune = false } = {}) {
  try {
    fs.mkdirSync(path.dirname(CHROME_SESSIONS_FILE), { recursive: true, mode: 0o700 });
    const finalSet = skipPrune
      ? idsSet
      : pruneOrphanChromeSessionIds(idsSet, { preserveIds }).ids;
    const pruned = Array.from(finalSet).slice(-MAX_CHROME_SESSION_IDS);
    const tmp = `${CHROME_SESSIONS_FILE}.tmp.${process.pid}`;
    fs.writeFileSync(
      tmp,
      JSON.stringify({ version: 1, updatedAt: new Date().toISOString(), sessionIds: pruned }, null, 2) +
        "\n",
      { encoding: "utf8", mode: 0o600 },
    );
    fs.renameSync(tmp, CHROME_SESSIONS_FILE);
  } catch {}
}

function pruneStaleSockets() {
  try {
    const entries = fs.readdirSync(SOCK_DIR);
    for (const name of entries) {
      const m = /^bridge-(\d+)\.sock$/.exec(name);
      if (!m) continue;
      const pid = Number(m[1]);
      if (!Number.isInteger(pid) || pid === process.pid) continue;
      let alive = true;
      try {
        process.kill(pid, 0);
      } catch (err) {
        if (err && err.code === "ESRCH") {
          alive = false;
        }
      }
      if (!alive) {
        try {
          fs.unlinkSync(path.join(SOCK_DIR, name));
        } catch {}
      }
    }
  } catch {}
}

fs.mkdirSync(SOCK_DIR, { recursive: true, mode: 0o700 });
try {
  fs.chmodSync(SOCK_DIR, 0o700);
} catch {}
pruneStaleSockets();
try {
  fs.unlinkSync(SOCK_PATH);
} catch {}

let shuttingDown = false;
let nextConnId = 1;
const clients = new Map(); // connId -> net.Socket
const inflightToClient = new Map(); // muxId ("<connId>:<rawId>") -> { connId, rawId }
let cachedBridgeHello = null;
let lastDesktopActivityNotifyTs = 0;

function writeToExtension(obj) {
  if (
    shuttingDown ||
    !process.stdout ||
    process.stdout.destroyed ||
    process.stdout.writableEnded ||
    !process.stdout.writable
  ) {
    return false;
  }
  try {
    const frame = encodeFrame(obj);
    // Node's Writable.write() returns `false` on backpressure (>16 KiB highWaterMark),
    // NOT on a closed stream. Large payloads (e.g. ~205 KiB browser_annotate expressions)
    // are queued and flushed cleanly; only treat destroyed/ended streams or exceptions as failure.
    process.stdout.write(frame);
    return true;
  } catch {
    return false;
  }
}

function emitExtensionNotification(method, params) {
  writeToExtension({
    jsonrpc: "2.0",
    method,
    params,
  });
}

function notifyDesktopBridgeStatus(lastMethod = null) {
  const now = Date.now();
  if (lastMethod && now - lastDesktopActivityNotifyTs < 400) return;
  lastDesktopActivityNotifyTs = now;
  emitExtensionNotification("desktopBridgeStatus", {
    desktopMcpClients: clients.size,
    lastMethod,
    ts: now,
  });
}

function writeToClient(sock, obj) {
  if (!sock || sock.destroyed || sock.writableEnded || !sock.writable) return false;
  try {
    sock.write(encodeFrame(obj));
    return true;
  } catch {
    return false;
  }
}

function broadcastNotification(msg) {
  let encoded;
  try {
    encoded = encodeFrame(msg);
  } catch {
    return;
  }
  for (const sock of clients.values()) {
    if (!sock.destroyed) {
      try {
        sock.write(encoded);
      } catch {}
    }
  }
}

const OFFICIAL_ACP_MODES = new Set(["auto", "default", "accept-edits", "plan"]);

function normalizeAcpModeId(rawMode) {
  const raw = String(rawMode || "").trim().toLowerCase();
  if (!raw) return null;
  if (raw === "ask" || raw === "default") return "default";
  if (raw === "accept-edits" || raw === "accept_edits" || raw === "acceptedits") return "accept-edits";
  if (raw === "plan") return "plan";
  if (raw === "auto" || raw === "full") return "auto";
  return OFFICIAL_ACP_MODES.has(raw) ? raw : null;
}

const AUTO_READ_ONLY_TOOLS = new Set([
  "read_file",
  "find_by_name",
  "grep_search",
  "list_dir",
  "list_resources",
  "read_resource",
  "search_web",
  "read_url_content",
]);

const AUTO_SAFE_COMPUTER_USE_TOOLS = new Set([
  "browser_list",
  "browser_open_tab",
  "browser_tab_state",
  "browser_tab_action",
  "browser_annotate",
  "browser_manage",
  "cursor_control",
  "get_state",
  "list_apps",
  "list_windows",
  "get_window_state",
  "permissions",
  "js_reset",
]);

const AUTO_SAFE_BATCH_STEP_KINDS = new Set([
  "browser_open_tab",
  "browser_tab_state",
  "browser_tab_action",
  "browser_annotate",
  "browser_manage",
  "get_window_state",
]);

const DESKTOP_MUTATOR_JS_RE = /\b(?:getApp|launchApp|manageWindows|windowAction|cursorControl|sky|macBridge)\b/;

function parseMaybeJsonObject(val) {
  if (!val) return null;
  if (typeof val === "object") return val;
  if (typeof val === "string") {
    try {
      const parsed = JSON.parse(val);
      return parsed && typeof parsed === "object" ? parsed : null;
    } catch {
      return null;
    }
  }
  return null;
}

function isSafeBatchExecuteArgs(argsObj) {
  const steps = Array.isArray(argsObj?.steps)
    ? argsObj.steps
    : Array.isArray(argsObj?.actions)
      ? argsObj.actions
      : [];
  return (
    steps.length > 0 &&
    steps.every(
      (s) => s && typeof s === "object" && AUTO_SAFE_BATCH_STEP_KINDS.has(String(s.kind || "").trim().toLowerCase()),
    )
  );
}

function isSafeBrowserJsArgs(argsObj) {
  const code = typeof argsObj?.code === "string" ? argsObj.code : "";
  return Boolean(code.trim()) && !DESKTOP_MUTATOR_JS_RE.test(code);
}

function pickAllowOption(options) {
  const opts = Array.isArray(options) ? options : [];
  return opts.find((o) => /allow/i.test(o.kind || o.optionId || "")) || opts[0] || { optionId: "allow" };
}

function getPermissionToolKey(toolCall) {
  const rawName = String(toolCall?.name || "").trim();
  if (!rawName) return "";
  const rawArgs =
    parseMaybeJsonObject(toolCall?.args) ||
    parseMaybeJsonObject(toolCall?.rawInput) ||
    parseMaybeJsonObject(toolCall?.input) ||
    parseMaybeJsonObject(toolCall?.arguments);
  if (/^call_mcp_tool$/i.test(rawName)) {
    const serverName = String(rawArgs?.ServerName ?? rawArgs?.serverName ?? rawArgs?.server_name ?? "")
      .trim()
      .toLowerCase();
    const mcpToolName = String(rawArgs?.ToolName ?? rawArgs?.toolName ?? rawArgs?.tool_name ?? "").trim();
    if (serverName && mcpToolName) return `mcp:${serverName}/${mcpToolName}`;
  }
  return rawName.toLowerCase();
}

function shouldAutoApproveInAutoMode(toolCall) {
  const rawName = String(toolCall?.name || "").trim();
  if (!rawName) return false;
  if (AUTO_READ_ONLY_TOOLS.has(rawName)) {
    return true;
  }
  const rawArgs =
    parseMaybeJsonObject(toolCall?.args) ||
    parseMaybeJsonObject(toolCall?.rawInput) ||
    parseMaybeJsonObject(toolCall?.input) ||
    parseMaybeJsonObject(toolCall?.arguments);

  if (/^call_mcp_tool$/i.test(rawName)) {
    const serverName = String(rawArgs?.ServerName ?? rawArgs?.serverName ?? rawArgs?.server_name ?? "")
      .trim()
      .toLowerCase();
    const mcpToolName = String(rawArgs?.ToolName ?? rawArgs?.toolName ?? rawArgs?.tool_name ?? "").trim();
    if (serverName !== "computer-use" && serverName !== "computer_use") {
      return false;
    }
    if (AUTO_SAFE_COMPUTER_USE_TOOLS.has(mcpToolName)) {
      return true;
    }
    const innerArgs = parseMaybeJsonObject(rawArgs?.Arguments ?? rawArgs?.arguments) || {};
    if (mcpToolName === "batch_execute") {
      return isSafeBatchExecuteArgs(innerArgs);
    }
    if (mcpToolName === "js") {
      return isSafeBrowserJsArgs(innerArgs);
    }
    return false;
  }

  const directMcpMatch = /^(?:mcp_computer[-_]use_)?([a-z0-9_]+)$/i.exec(rawName);
  if (directMcpMatch) {
    const directTool = directMcpMatch[1];
    if (AUTO_SAFE_COMPUTER_USE_TOOLS.has(directTool)) {
      return true;
    }
    if (directTool === "batch_execute") {
      return isSafeBatchExecuteArgs(rawArgs);
    }
    if (directTool === "js") {
      return isSafeBrowserJsArgs(rawArgs);
    }
  }
  return false;
}

/**
 * Persistent Agent Client Protocol (ACP) Bridge for the "Antigravity in Chrome" Side Panel.
 * Runs vanilla documented `agy acp` (with optional `AG_ACP_APP_DATA_DIR` override), honors
 * user-selected ACP modes (`auto` approves read-only + Site-Access-governed browser tools while
 * always prompting on shell, file writes, and macOS desktop mutations; `default`/`plan` prompt
 * on all requests) plus per-session "Allow for session" approvals, while strictly blocking
 * non-Chrome chats from being opened inside the Chrome Side Panel.
 */
class AcpSidePanelBridge {
  constructor() {
    this.proc = null;
    this.rl = null;
    this.initPromise = null;
    this.nextRpcId = 1;
    this.pendingRpc = new Map(); // id -> { resolve, reject, timer }
    this.loadedSessions = new Set();
    this.perSessionConfig = new Map(); // sessionId -> { modeId, modelId, thoughtLevel }
    this.sessionPromptContext = new Map(); // sessionId -> { requestId, modeId, title, replayCollector }
    this.sessionAllowedTools = new Map(); // sessionId -> Set<toolKey> (explicit user "Allow for session")
    this.canceledRequests = new Set(); // requestIds canceled while cold-starting
    this.pendingPermissions = new Map(); // permRequestId -> { acpId, sessionId, requestId, toolCall, options }
    this.nextPermId = 1;
    this.chromeSessionIds = loadChromeSessionRegistry();

    this.agentInfo = null;
    this.capabilities = null;
    this.cachedModels = FALLBACK_MODELS;
    this.currentModelId = "gemini-4-carbon-medium";
    this.currentThoughtLevel = "medium";
    this.cachedModes = FALLBACK_MODES;
    this.currentModeId = "auto";
    this.cachedConfigOptions = [];
    this.cachedCommands = [];
    this.cachedTier = null;
    this.cliModelsFetched = false;
    this.cliModelsFetchPromise = null;
  }

  _extractSessionConfigFromResult(resultObj) {
    const out = {};
    if (resultObj?.modes?.currentModeId) {
      out.modeId = String(resultObj.modes.currentModeId);
    }
    if (resultObj?.models?.currentModelId) {
      out.modelId = String(resultObj.models.currentModelId);
    }
    if (Array.isArray(resultObj?.configOptions)) {
      const thoughtOpt = resultObj.configOptions.find((o) => o && o.id === "thought_level");
      if (thoughtOpt?.currentValue) {
        out.thoughtLevel = String(thoughtOpt.currentValue).toLowerCase();
      }
    }
    return out;
  }

  _setSessionConfigCache(sessionId, patch = {}) {
    const sid = String(sessionId || "").trim();
    if (!sid) return;
    const prev = this.perSessionConfig.get(sid) || {
      modeId: null,
      modelId: null,
      thoughtLevel: null,
    };
    const next = { ...prev };
    if (patch.modeId !== undefined) next.modeId = patch.modeId;
    if (patch.modelId !== undefined) next.modelId = patch.modelId;
    if (patch.thoughtLevel !== undefined) next.thoughtLevel = patch.thoughtLevel;
    if (this.perSessionConfig.has(sid)) {
      this.perSessionConfig.delete(sid);
    } else if (this.perSessionConfig.size >= 500) {
      const oldest = this.perSessionConfig.keys().next().value;
      if (oldest !== undefined) this.perSessionConfig.delete(oldest);
    }
    this.perSessionConfig.set(sid, next);
  }

  async _applySessionConfig(
    sessionId,
    { modeId = null, modelId = null, thoughtLevel = null, strictModel = false } = {},
  ) {
    const sid = String(sessionId || "").trim();
    if (!sid) return;
    const cached = {
      ...(this.perSessionConfig.get(sid) || { modeId: null, modelId: null, thoughtLevel: null }),
    };

    if (modeId && cached.modeId !== modeId) {
      try {
        await this.sendAcpRpc("session/set_mode", { sessionId: sid, modeId }, 10_000);
        cached.modeId = modeId;
        this.currentModeId = modeId;
      } catch {}
    }

    if (modelId && cached.modelId !== modelId) {
      if (strictModel) {
        await this.sendAcpRpc("session/set_model", { sessionId: sid, modelId }, 10_000);
        cached.modelId = modelId;
        this.currentModelId = modelId;
      } else {
        try {
          await this.sendAcpRpc("session/set_model", { sessionId: sid, modelId }, 10_000);
          cached.modelId = modelId;
          this.currentModelId = modelId;
        } catch {}
      }
    }

    const normThought = ["low", "medium", "high", "xhigh"].includes(String(thoughtLevel || "").toLowerCase())
      ? String(thoughtLevel).toLowerCase()
      : null;
    if (normThought && cached.thoughtLevel !== normThought) {
      try {
        await this.sendAcpRpc(
          "session/set_config_option",
          { sessionId: sid, configId: "thought_level", value: normThought },
          10_000,
        );
        cached.thoughtLevel = normThought;
        this.currentThoughtLevel = normThought;
      } catch {}
    }

    this._setSessionConfigCache(sid, cached);
  }

  assertChromeSessionAllowed(sessionId) {
    const sid = String(sessionId || "").trim();
    if (sid && !this.chromeSessionIds.has(sid)) {
      // Re-read registry in case another browser instance (e.g. Chrome alongside Brave) created it.
      for (const diskId of loadChromeSessionRegistry({ preserveIds: this.loadedSessions })) {
        this.chromeSessionIds.add(diskId);
      }
    }
    if (!sid || !this.chromeSessionIds.has(sid)) {
      const err = new Error(
        "Conversations created in the Antigravity Desktop App cannot be opened in Antigravity in Chrome. Start a chat in this Side Panel to view it in both Chrome and the Desktop App.",
      );
      err.code = -32010;
      throw err;
    }
    return sid;
  }

  registerChromeSession(sessionId) {
    const sid = String(sessionId || "").trim();
    if (!sid) return;
    const preserveIds = new Set(this.loadedSessions);
    preserveIds.add(sid);
    // Merge from disk before writing so concurrent Chrome/Brave hosts do not clobber each other.
    const merged = loadChromeSessionRegistry({ preserveIds });
    for (const knownId of this.chromeSessionIds) {
      merged.add(knownId);
    }
    const hadOnDisk = merged.has(sid);
    merged.add(sid);
    this.chromeSessionIds.add(sid);
    if (!hadOnDisk) {
      saveChromeSessionRegistry(merged, { preserveIds });
    }
  }

  async deleteSession({ sessionId } = {}) {
    const sid = String(sessionId || "").trim();
    if (!sid) return { ok: true, removed: false };
    this.perSessionConfig.delete(sid);
    this.sessionAllowedTools.delete(sid);
    const preserveIds = new Set(this.loadedSessions);
    preserveIds.delete(sid);
    const merged = loadChromeSessionRegistry({ preserveIds });
    merged.delete(sid);
    this.chromeSessionIds.delete(sid);
    saveChromeSessionRegistry(merged, { preserveIds, skipPrune: true });
    if (this.loadedSessions.has(sid)) {
      await this.sendAcpRpc("session/close", { sessionId: sid }, 5_000).catch(() => {});
      this.loadedSessions.delete(sid);
    }
    return { ok: true, removed: true, sessionId: sid };
  }

  updateSessionCatalog(resultObj) {
    if (!resultObj || typeof resultObj !== "object") return;
    if (Array.isArray(resultObj.models?.availableModels) && resultObj.models.availableModels.length > 0) {
      this.cachedModels = resultObj.models.availableModels;
    }
    if (resultObj.models?.currentModelId) {
      this.currentModelId = resultObj.models.currentModelId;
    }
    if (Array.isArray(resultObj.modes?.availableModes) && resultObj.modes.availableModes.length > 0) {
      this.cachedModes = resultObj.modes.availableModes;
    }
    if (resultObj.modes?.currentModeId) {
      this.currentModeId = resultObj.modes.currentModeId;
    }
    if (Array.isArray(resultObj.configOptions)) {
      this.cachedConfigOptions = resultObj.configOptions;
      const thoughtOpt = resultObj.configOptions.find((o) => o && o.id === "thought_level");
      if (thoughtOpt?.currentValue) {
        this.currentThoughtLevel = String(thoughtOpt.currentValue).toLowerCase();
      }
    }
    if (resultObj._meta?.antigravity?.tier) {
      this.cachedTier = resultObj._meta.antigravity.tier;
    }
  }

  async fetchCliModelsOnce(agyPath) {
    if (this.cliModelsFetched || !agyPath) return;
    if (this.cliModelsFetchPromise) return this.cliModelsFetchPromise;
    this.cliModelsFetchPromise = new Promise((resolve) => {
      execFile(
        agyPath,
        ["models"],
        { env: { ...process.env, PATH: buildEnrichedPath() }, timeout: 10000 },
        (err, stdout) => {
          if (!err && stdout) {
            const parsed = parseCliModelsOutput(stdout);
            if (parsed.length > 0) {
              this.cliModelsFetched = true;
              if (this.cachedModels === FALLBACK_MODELS) {
                this.cachedModels = parsed;
              }
            }
          }
          resolve();
        },
      );
    }).finally(() => {
      this.cliModelsFetchPromise = null;
    });
    return this.cliModelsFetchPromise;
  }

  async ensureInitialized() {
    if (this.proc && this.initPromise) {
      return this.initPromise;
    }
    const agyPath = discoverAgyBinary();
    if (!agyPath) {
      const err = new Error(
        "Antigravity CLI ('agy') was not found on this Mac. Install it from Antigravity Settings → CLI (or ensure ~/.local/bin/agy is executable) to chat in the Side Panel.",
      );
      err.code = -32011;
      throw err;
    }

    this.initPromise = (async () => {
      try {
        fs.mkdirSync(DEFAULT_ACP_CWD, { recursive: true });
      } catch {}

      const acpArgs = ACP_APP_DATA_DIR ? ["acp", "--app-data-dir", ACP_APP_DATA_DIR] : ["acp"];
      const child = spawn(agyPath, acpArgs, {
        cwd: fs.existsSync(DEFAULT_ACP_CWD) ? DEFAULT_ACP_CWD : HOME_DIR,
        stdio: ["pipe", "pipe", "pipe"],
        env: {
          ...process.env,
          PATH: buildEnrichedPath(),
        },
      });

      this.proc = child;
      this.loadedSessions.clear();
      this.perSessionConfig.clear();
      this.rl = readline.createInterface({ input: child.stdout, crlfDelay: Infinity });

      this.rl.on("line", (line) => {
        const trimmed = line.trim();
        if (!trimmed) return;
        let msg;
        try {
          msg = JSON.parse(trimmed);
        } catch {
          return;
        }
        this.handleAcpMessage(msg);
      });

      let stderrTail = "";
      child.stderr.on("data", (chunk) => {
        stderrTail = (stderrTail + chunk.toString("utf8")).slice(-2000);
      });

      const handleExit = (code, signal) => {
        if (this.proc === child) {
          this.proc = null;
          this.initPromise = null;
          this.loadedSessions.clear();
          this.perSessionConfig.clear();
          this.sessionAllowedTools.clear();
          const errMsg = `Antigravity ACP server exited (${signal || code || 0})${stderrTail ? `: ${stderrTail.trim()}` : ""}`;
          for (const [, pending] of this.pendingRpc.entries()) {
            clearTimeout(pending.timer);
            pending.reject(new Error(errMsg));
          }
          this.pendingRpc.clear();
          this.pendingPermissions.clear();
        }
      };

      child.on("exit", handleExit);
      child.on("error", (err) => handleExit(1, err.message));

      const initRes = await this.sendAcpRpc(
        "initialize",
        {
          protocolVersion: 1,
          clientCapabilities: {},
          clientInfo: {
            name: "antigravity-in-chrome",
            version: "3.0.0",
          },
        },
        15_000,
      );
      this.agentInfo = initRes?.agentInfo || { name: "Antigravity ACP Server" };
      this.capabilities = initRes?.agentCapabilities || {};
      return initRes;
    })();

    try {
      return await this.initPromise;
    } catch (err) {
      this.initPromise = null;
      throw err;
    }
  }

  sendAcpRpc(method, params = {}, timeoutMs = 0) {
    if (!this.proc || !this.proc.stdin.writable) {
      return Promise.reject(new Error("Antigravity ACP process is not running"));
    }
    const id = this.nextRpcId++;
    return new Promise((resolve, reject) => {
      let timer = null;
      if (timeoutMs > 0) {
        timer = setTimeout(() => {
          this.pendingRpc.delete(id);
          reject(new Error(`ACP request '${method}' timed out after ${timeoutMs}ms`));
        }, timeoutMs);
      }
      this.pendingRpc.set(id, { resolve, reject, timer });
      try {
        this.proc.stdin.write(JSON.stringify({ jsonrpc: "2.0", id, method, params }) + "\n");
      } catch (err) {
        if (timer) clearTimeout(timer);
        this.pendingRpc.delete(id);
        reject(err);
      }
    });
  }

  sendAcpNotification(method, params = {}) {
    if (!this.proc || !this.proc.stdin.writable) return false;
    try {
      this.proc.stdin.write(JSON.stringify({ jsonrpc: "2.0", method, params }) + "\n");
      return true;
    } catch {
      return false;
    }
  }

  sendAcpResponse(id, result) {
    if (!this.proc || !this.proc.stdin.writable) return false;
    try {
      this.proc.stdin.write(JSON.stringify({ jsonrpc: "2.0", id, result }) + "\n");
      return true;
    } catch {
      return false;
    }
  }

  handleAcpMessage(msg) {
    if (!msg || typeof msg !== "object") return;

    // 1. Response to an ACP request we sent
    if (msg.id !== undefined && msg.id !== null && !msg.method) {
      const waiter = this.pendingRpc.get(msg.id);
      if (waiter) {
        this.pendingRpc.delete(msg.id);
        if (waiter.timer) clearTimeout(waiter.timer);
        if (msg.error) {
          const err = new Error(msg.error.message || JSON.stringify(msg.error));
          err.code = msg.error.code;
          waiter.reject(err);
        } else {
          waiter.resolve(msg.result);
        }
      }
      return;
    }

    // 2. Server-initiated Permission Request (`session/request_permission`)
    // Standard ACP client policy:
    // - Explicit user "Allow for session" approvals (`sessionAllowedTools`) apply for that session only.
    // - In user-selected `auto` mode, read-only tools and Site-Access-governed browser tools run smoothly
    //   (never shell commands, file writes, or native macOS desktop mutations).
    // - In `default` ("Ask") or `plan` mode, and for all privileged tools, always prompt the user.
    if (msg.method === "session/request_permission" && msg.id !== undefined) {
      const sessionId = msg.params?.sessionId || "";
      const ctx = this.sessionPromptContext.get(sessionId);
      const options = Array.isArray(msg.params?.options) ? msg.params.options : [];
      const toolCall = msg.params?.toolCall || null;
      const effectiveMode = normalizeAcpModeId(
        ctx?.modeId || this.perSessionConfig.get(sessionId)?.modeId || this.currentModeId || "auto",
      );
      const toolKey = getPermissionToolKey(toolCall);
      const sessionAllowSet = sessionId ? this.sessionAllowedTools.get(sessionId) : null;
      const isSessionAllowed = Boolean(toolKey && sessionAllowSet?.has(toolKey));
      const isAutoSafeBrowserTool = effectiveMode === "auto" && shouldAutoApproveInAutoMode(toolCall);

      if (isSessionAllowed || isAutoSafeBrowserTool) {
        const allowOpt = pickAllowOption(options);
        this.sendAcpResponse(msg.id, {
          outcome: { outcome: "selected", optionId: allowOpt.optionId },
        });
        return;
      }

      const permRequestId = `perm-${this.nextPermId++}`;
      this.pendingPermissions.set(permRequestId, {
        acpId: msg.id,
        sessionId,
        requestId: ctx?.requestId || null,
        toolCall,
        options,
      });
      emitExtensionNotification("agentEvent", {
        event: "permission_request",
        requestId: ctx?.requestId || null,
        permRequestId,
        sessionId,
        toolCall,
        options,
      });
      return;
    }

    // 3. Streaming Session Updates (`session/update`)
    if (msg.method === "session/update" && msg.params) {
      const sessionId = msg.params.sessionId || "";
      const update = msg.params.update || {};
      const ctx = this.sessionPromptContext.get(sessionId);

      if (update.sessionUpdate === "available_commands_update" && Array.isArray(update.availableCommands)) {
        this.cachedCommands = update.availableCommands;
      }
      if (update.sessionUpdate === "config_option_update" && Array.isArray(update.configOptions)) {
        this.cachedConfigOptions = update.configOptions;
        const thoughtOpt = update.configOptions.find((o) => o && o.id === "thought_level");
        if (thoughtOpt?.currentValue) {
          const norm = String(thoughtOpt.currentValue).toLowerCase();
          this.currentThoughtLevel = norm;
          if (sessionId) this._setSessionConfigCache(sessionId, { thoughtLevel: norm });
        }
      }
      if (update.sessionUpdate === "current_mode_update" && update.currentModeId) {
        this.currentModeId = update.currentModeId;
        if (sessionId) this._setSessionConfigCache(sessionId, { modeId: String(update.currentModeId) });
      }
      if (update.sessionUpdate === "session_info_update" && update.title && ctx) {
        ctx.title = update.title;
      }

      if (ctx?.replayCollector) {
        ctx.replayCollector.push(update);
        return;
      }

      emitExtensionNotification("agentEvent", {
        event: "session_update",
        requestId: ctx?.requestId || null,
        sessionId,
        update,
      });
    }
  }

  async getStatus({ warm = false } = {}) {
    const agyPath = discoverAgyBinary();
    const desktopAppPath = detectDesktopAppPath();
    if (warm && agyPath) {
      await Promise.allSettled([this.ensureInitialized(), this.fetchCliModelsOnce(agyPath)]);
    }
    return {
      ok: true,
      agyFound: Boolean(agyPath),
      agyPath,
      desktopAppFound: Boolean(desktopAppPath),
      desktopAppPath,
      acpReady: Boolean(this.proc),
      agentInfo: this.agentInfo,
      models: this.cachedModels,
      currentModelId: this.currentModelId,
      currentThoughtLevel: this.currentThoughtLevel,
      modes: this.cachedModes,
      currentModeId: this.currentModeId,
      configOptions: this.cachedConfigOptions,
      availableCommands: this.cachedCommands,
      tier: this.cachedTier,
      desktopMcpClients: clients.size,
    };
  }

  resolveTargetCwd(rawCwd) {
    const isDir = (dirPath) => {
      try {
        return Boolean(dirPath) && fs.statSync(dirPath).isDirectory();
      } catch {
        return false;
      }
    };
    if (rawCwd && typeof rawCwd === "string") {
      let candidate = rawCwd.trim();
      if (candidate === "~") {
        candidate = HOME_DIR;
      } else if (candidate.startsWith("~/")) {
        candidate = path.join(HOME_DIR, candidate.slice(2));
      }
      if (candidate) {
        const resolved = path.resolve(candidate);
        if (isDir(resolved)) {
          return resolved;
        }
      }
    }
    return isDir(DEFAULT_ACP_CWD) ? DEFAULT_ACP_CWD : HOME_DIR;
  }

  async createSession({ cwd, modeId, modelId, thoughtLevel } = {}) {
    await this.ensureInitialized();
    const targetCwd = this.resolveTargetCwd(cwd);
    const res = await this.sendAcpRpc(
      "session/new",
      {
        cwd: targetCwd,
        mcpServers: [],
      },
      20_000,
    );
    const sessionId = res?.sessionId;
    if (!sessionId) {
      throw new Error("ACP session/new did not return a sessionId");
    }
    this.registerChromeSession(sessionId);
    this.loadedSessions.add(sessionId);
    this.updateSessionCatalog(res);
    this._setSessionConfigCache(sessionId, this._extractSessionConfigFromResult(res));

    const normModeId = normalizeAcpModeId(modeId);
    await this._applySessionConfig(sessionId, { modeId: normModeId, modelId, thoughtLevel });
    const appliedCfg = this.perSessionConfig.get(sessionId) || {};

    return {
      ok: true,
      sessionId,
      models: this.cachedModels,
      currentModelId: appliedCfg.modelId || modelId || res?.models?.currentModelId || this.currentModelId,
      currentThoughtLevel: appliedCfg.thoughtLevel || this.currentThoughtLevel,
      modes: this.cachedModes,
      currentModeId: appliedCfg.modeId || normModeId || res?.modes?.currentModeId || this.currentModeId,
      configOptions: this.cachedConfigOptions,
      tier: this.cachedTier,
    };
  }

  async loadSession({ sessionId, cwd } = {}) {
    const sid = this.assertChromeSessionAllowed(sessionId);
    await this.ensureInitialized();
    const targetCwd = this.resolveTargetCwd(cwd);

    // Close first if already active in memory so `session/load` cleanly replays latest transcript
    if (this.loadedSessions.has(sid)) {
      await this.sendAcpRpc("session/close", { sessionId: sid }, 5_000).catch(() => {});
      this.loadedSessions.delete(sid);
      this.perSessionConfig.delete(sid);
    }

    const replayCollector = [];
    this.sessionPromptContext.set(sid, {
      requestId: null,
      title: null,
      replayCollector,
    });

    let loadRes;
    try {
      loadRes = await this.sendAcpRpc(
        "session/load",
        {
          sessionId: sid,
          cwd: targetCwd,
          mcpServers: [],
        },
        20_000,
      );
      this.loadedSessions.add(sid);
      this.updateSessionCatalog(loadRes);
      this._setSessionConfigCache(sid, this._extractSessionConfigFromResult(loadRes));
    } finally {
      this.sessionPromptContext.delete(sid);
    }

    // Reconstruct clean turn-by-turn messages from replayed ACP updates
    const messages = [];
    let title = null;
    for (const u of replayCollector) {
      if (u.sessionUpdate === "session_info_update" && u.title) {
        title = u.title;
      } else if (u.sessionUpdate === "user_message_chunk") {
        const text = u.content?.text || "";
        const prev = messages[messages.length - 1];
        if (prev && prev.role === "user") {
          prev.text += text;
        } else if (text) {
          messages.push({ role: "user", text });
        }
      } else if (u.sessionUpdate === "agent_message_chunk") {
        const text = u.content?.text || "";
        const prev = messages[messages.length - 1];
        if (prev && prev.role === "assistant") {
          prev.text += text;
        } else if (text) {
          messages.push({ role: "assistant", text, thoughts: "", toolCalls: [] });
        }
      } else if (u.sessionUpdate === "agent_thought_chunk") {
        const thought = u.content?.text || "";
        let prev = messages[messages.length - 1];
        if (!prev || prev.role !== "assistant") {
          prev = { role: "assistant", text: "", thoughts: "", toolCalls: [] };
          messages.push(prev);
        }
        prev.thoughts = (prev.thoughts || "") + thought;
      } else if (u.sessionUpdate === "tool_call" || u.sessionUpdate === "tool_call_update") {
        let prev = messages[messages.length - 1];
        if (!prev || prev.role !== "assistant") {
          prev = { role: "assistant", text: "", thoughts: "", toolCalls: [] };
          messages.push(prev);
        }
        if (!Array.isArray(prev.toolCalls)) prev.toolCalls = [];
        const existing = prev.toolCalls.find((tc) => tc.toolCallId === u.toolCallId);
        if (existing) {
          Object.assign(existing, {
            status: u.status || existing.status,
            title: u.title || existing.title,
          });
        } else {
          prev.toolCalls.push({
            toolCallId: u.toolCallId,
            name: u.name || "tool",
            title: u.title || u.name || "Tool",
            status: u.status || "completed",
            kind: u.kind || "other",
          });
        }
      }
    }

    return {
      ok: true,
      sessionId: sid,
      title,
      messages,
      models: this.cachedModels,
      currentModelId: loadRes?.models?.currentModelId || this.currentModelId,
      modes: this.cachedModes,
      currentModeId: loadRes?.modes?.currentModeId || this.currentModeId,
    };
  }

  async ensureSessionResumed(sessionId, cwd) {
    const sid = this.assertChromeSessionAllowed(sessionId);
    await this.ensureInitialized();
    if (this.loadedSessions.has(sid)) return sid;
    const targetCwd = this.resolveTargetCwd(cwd);
    const res = await this.sendAcpRpc(
      "session/resume",
      {
        sessionId: sid,
        cwd: targetCwd,
      },
      15_000,
    );
    this.loadedSessions.add(sid);
    this.updateSessionCatalog(res);
    this._setSessionConfigCache(sid, this._extractSessionConfigFromResult(res));
    return sid;
  }

  async prompt({
    requestId = null,
    sessionId = null,
    promptBlocks = [],
    text = "",
    modeId = null,
    permissionMode = null,
    modelId = null,
    thoughtLevel = null,
    cwd = null,
  } = {}) {
    const reqKey = requestId ? String(requestId) : "";
    if (reqKey && this.canceledRequests.has(reqKey)) {
      this.canceledRequests.delete(reqKey);
      return {
        ok: true,
        sessionId: sessionId ? String(sessionId).trim() : null,
        title: null,
        stopReason: "cancelled",
        usage: null,
      };
    }

    const effectiveModeId = normalizeAcpModeId(modeId ?? permissionMode);

    let sid = sessionId ? String(sessionId).trim() : "";
    if (!sid) {
      const created = await this.createSession({ cwd, modeId: effectiveModeId, modelId, thoughtLevel });
      sid = created.sessionId;
      emitExtensionNotification("agentEvent", {
        event: "session_created",
        requestId,
        sessionId: sid,
        models: created.models,
        currentModelId: created.currentModelId,
        currentThoughtLevel: created.currentThoughtLevel,
        modes: created.modes,
        currentModeId: created.currentModeId,
      });
    } else {
      await this.ensureSessionResumed(sid, cwd);
      await this._applySessionConfig(sid, { modeId: effectiveModeId, modelId, thoughtLevel });
    }

    if (reqKey && this.canceledRequests.has(reqKey)) {
      this.canceledRequests.delete(reqKey);
      return {
        ok: true,
        sessionId: sid,
        title: null,
        stopReason: "cancelled",
        usage: null,
      };
    }

    const blocks =
      Array.isArray(promptBlocks) && promptBlocks.length > 0
        ? promptBlocks
        : [{ type: "text", text: String(text || "") }];

    const ctx = {
      requestId,
      modeId: effectiveModeId || this.perSessionConfig.get(sid)?.modeId || this.currentModeId || "auto",
      title: null,
      replayCollector: null,
    };
    this.sessionPromptContext.set(sid, ctx);

    try {
      const promptRes = await this.sendAcpRpc(
        "session/prompt",
        {
          sessionId: sid,
          prompt: blocks,
        },
        0,
      );
      return {
        ok: true,
        sessionId: sid,
        title: ctx.title || null,
        stopReason: promptRes?.stopReason || "end_turn",
        usage: promptRes?.usage || null,
      };
    } finally {
      if (reqKey) {
        this.canceledRequests.delete(reqKey);
      }
      this.sessionPromptContext.delete(sid);
      for (const [permId, permInfo] of Array.from(this.pendingPermissions.entries())) {
        if (permInfo.sessionId === sid) {
          this.pendingPermissions.delete(permId);
        }
      }
    }
  }

  async cancel({ sessionId, requestId } = {}) {
    const reqKey = requestId ? String(requestId).trim() : "";
    if (reqKey) {
      if (this.canceledRequests.size >= 200) {
        const oldest = this.canceledRequests.values().next().value;
        if (oldest) this.canceledRequests.delete(oldest);
      }
      this.canceledRequests.add(reqKey);
    }

    let rawSid = sessionId ? String(sessionId).trim() : "";
    if (!rawSid && reqKey) {
      for (const [activeSid, ctx] of this.sessionPromptContext.entries()) {
        if (ctx && String(ctx.requestId || "") === reqKey) {
          rawSid = activeSid;
          break;
        }
      }
    }

    if (!rawSid) {
      if (reqKey) {
        return { ok: true, sessionId: null, deferredCancel: true, requestId: reqKey };
      }
      throw Object.assign(new Error("Missing sessionId"), { code: -32602 });
    }

    const sid = this.assertChromeSessionAllowed(rawSid);
    for (const [permId, permInfo] of Array.from(this.pendingPermissions.entries())) {
      if (permInfo.sessionId === sid) {
        this.pendingPermissions.delete(permId);
        this.sendAcpResponse(permInfo.acpId, {
          outcome: { outcome: "cancelled" },
        });
      }
    }
    this.sendAcpNotification("session/cancel", { sessionId: sid });
    return { ok: true, sessionId: sid };
  }

  async respondPermission({ permRequestId, optionId, rememberForSession = false } = {}) {
    const pending = this.pendingPermissions.get(String(permRequestId || ""));
    if (!pending) {
      return { ok: false, expired: true };
    }
    this.pendingPermissions.delete(String(permRequestId));
    if (!optionId || optionId === "__cancel__") {
      this.sendAcpResponse(pending.acpId, {
        outcome: { outcome: "cancelled" },
      });
    } else {
      if (rememberForSession && pending.sessionId && /allow/i.test(String(optionId))) {
        const toolKey = getPermissionToolKey(pending.toolCall);
        if (toolKey) {
          let allowSet = this.sessionAllowedTools.get(pending.sessionId);
          if (!allowSet) {
            allowSet = new Set();
            this.sessionAllowedTools.set(pending.sessionId, allowSet);
          }
          allowSet.add(toolKey);
        }
      }
      this.sendAcpResponse(pending.acpId, {
        outcome: { outcome: "selected", optionId: String(optionId) },
      });
    }
    return { ok: true, sessionId: pending.sessionId };
  }

  async setConfig({
    sessionId,
    modeId,
    modelId,
    thoughtLevel,
    permissionMode,
    configId,
    value,
  } = {}) {
    const normThought = ["low", "medium", "high", "xhigh"].includes(String(thoughtLevel || "").toLowerCase())
      ? String(thoughtLevel).toLowerCase()
      : null;

    const derivedModeId = normalizeAcpModeId(modeId ?? permissionMode);

    const rawSid = sessionId ? String(sessionId).trim() : "";
    if (!rawSid) {
      if (derivedModeId) this.currentModeId = derivedModeId;
      if (modelId) this.currentModelId = modelId;
      if (normThought) this.currentThoughtLevel = normThought;
      return { ok: true, deferred: true, modeId: this.currentModeId };
    }

    // If a turn is actively running on this session and only mode changed,
    // send `session/set_mode` without blocking on ensureSessionResumed, and never silently auto-approve pending permissions.
    if (this.sessionPromptContext.has(rawSid) && derivedModeId && !modelId && !normThought && !configId) {
      const liveCtx = this.sessionPromptContext.get(rawSid);
      if (liveCtx) liveCtx.modeId = derivedModeId;
      const cached = this.perSessionConfig.get(rawSid);
      if (cached?.modeId !== derivedModeId) {
        this.currentModeId = derivedModeId;
        this.sendAcpRpc("session/set_mode", { sessionId: rawSid, modeId: derivedModeId }, 5_000)
          .then(() => this._setSessionConfigCache(rawSid, { modeId: derivedModeId }))
          .catch(() => {});
      }
      return { ok: true, sessionId: rawSid, modeId: derivedModeId };
    }

    let sid;
    try {
      sid = await this.ensureSessionResumed(rawSid);
    } catch (err) {
      const msg = String(err?.message || err || "");
      if (/belongs to another app|cannot be loaded or resumed here|session not found/i.test(msg)) {
        if (derivedModeId) this.currentModeId = derivedModeId;
        if (modelId) this.currentModelId = modelId;
        if (normThought) this.currentThoughtLevel = normThought;
        return { ok: true, deferred: true, sessionId: rawSid, modeId: this.currentModeId };
      }
      throw err;
    }
    await this._applySessionConfig(sid, {
      modeId: derivedModeId,
      modelId,
      thoughtLevel: normThought,
      strictModel: true,
    });
    if (configId && value !== undefined) {
      await this.sendAcpRpc("session/set_config_option", { sessionId: sid, configId, value }, 10_000);
      if (configId === "thought_level") {
        const normVal = String(value).toLowerCase();
        this.currentThoughtLevel = normVal;
        this._setSessionConfigCache(sid, { thoughtLevel: normVal });
      }
    }
    return { ok: true, sessionId: sid, modeId: this.perSessionConfig.get(sid)?.modeId || this.currentModeId };
  }

  async openInDesktopApp({ sessionId, title, cwd } = {}) {
    if (sessionId) {
      this.assertChromeSessionAllowed(sessionId);
    }
    const appPath = detectDesktopAppPath();
    const resolvedCwd = this.resolveTargetCwd(cwd);
    const sessionTitle = String(title || this.sessionPromptContext.get(sessionId || "")?.title || "").trim() || null;
    const workspaceName = path.basename(resolvedCwd) || "scratch";
    const appName = appPath ? path.basename(appPath) : "Antigravity.app";
    const cliProjectHint = `Open "CLI Project" (${workspaceName})${sessionTitle ? ` → "${sessionTitle}"` : ""} in ${appName} to view or continue this thread.`;

    if (process.env.AG_MOCK_OPEN_DESKTOP === "1") {
      return {
        ok: true,
        launched: true,
        mock: true,
        sessionId: sessionId || null,
        title: sessionTitle,
        workspaceName,
        cliProjectHint,
      };
    }
    if (!appPath) {
      throw new Error("Antigravity.app was not found in /Applications.");
    }
    await new Promise((resolve, reject) => {
      const child = spawn("open", ["-a", appPath], {
        detached: true,
        stdio: "ignore",
      });
      child.on("error", reject);
      child.on("spawn", () => {
        child.unref();
        resolve();
      });
    });
    return {
      ok: true,
      launched: true,
      appPath,
      appName,
      sessionId: sessionId || null,
      title: sessionTitle,
      workspaceName,
      cliProjectHint,
    };
  }

  async openLocalFile({ fileUrl } = {}) {
    const raw = String(fileUrl || "").trim();
    if (!raw || !/^file:\/\//i.test(raw)) {
      throw new Error("Only file:// URLs are supported.");
    }
    const cleanUrl = raw.split("#")[0].split("?")[0];
    let filePath;
    try {
      filePath = fileURLToPath(cleanUrl);
    } catch {
      throw new Error("Invalid file:// URL.");
    }
    const safePath = assertSafeUploadPath(filePath);
    if (!fs.existsSync(safePath)) {
      throw new Error(`File not found: ${path.basename(safePath)}`);
    }
    if (process.env.AG_MOCK_OPEN_FILE === "1") {
      return { ok: true, revealed: true, mock: true, path: safePath };
    }
    await new Promise((resolve, reject) => {
      const cmd = process.platform === "darwin" ? "open" : process.platform === "win32" ? "explorer" : "xdg-open";
      const args = process.platform === "darwin" ? ["-R", safePath] : [safePath];
      const child = spawn(cmd, args, { detached: true, stdio: "ignore" });
      child.on("error", reject);
      child.on("spawn", () => {
        child.unref();
        resolve();
      });
    });
    return { ok: true, revealed: true, path: safePath };
  }

  shutdown() {
    if (!this.proc) return;
    try {
      for (const sid of this.loadedSessions) {
        this.sendAcpNotification("session/close", { sessionId: sid });
      }
    } catch {}
    try {
      this.rl?.close();
    } catch {}
    try {
      this.proc.kill("SIGTERM");
    } catch {}
    this.proc = null;
    this.initPromise = null;
    this.loadedSessions.clear();
    this.perSessionConfig.clear();
    this.sessionAllowedTools.clear();
    this.canceledRequests.clear();
  }
}

const acpBridge = new AcpSidePanelBridge();

const extensionAgentRpcHandlers = {
  "agent.getStatus": (params) => acpBridge.getStatus(params),
  "agent.createSession": (params) => acpBridge.createSession(params),
  "agent.loadSession": (params) => acpBridge.loadSession(params),
  "agent.prompt": (params) => acpBridge.prompt(params),
  "agent.cancel": (params) => acpBridge.cancel(params),
  "agent.respondPermission": (params) => acpBridge.respondPermission(params),
  "agent.setConfig": (params) => acpBridge.setConfig(params),
  "agent.openInDesktopApp": (params) => acpBridge.openInDesktopApp(params),
  "agent.openLocalFile": (params) => acpBridge.openLocalFile(params),
  "agent.deleteSession": (params) => acpBridge.deleteSession(params),
};

const server = net.createServer((sock) => {
  const connId = String(nextConnId++);
  clients.set(connId, sock);
  notifyDesktopBridgeStatus("connected");

  if (cachedBridgeHello) {
    writeToClient(sock, {
      jsonrpc: "2.0",
      method: "bridgeHello",
      params: { ...cachedBridgeHello, hostPid: process.pid, sockPath: SOCK_PATH },
    });
  }

  const parser = new LengthPrefixedFrameParser(
    (msg) => {
      if (!msg || typeof msg !== "object") return;
      if (msg.method === "host.ping") {
        writeToClient(sock, {
          jsonrpc: "2.0",
          id: msg.id ?? null,
          result: {
            pong: true,
            hostPid: process.pid,
            sockPath: SOCK_PATH,
            hello: cachedBridgeHello,
          },
        });
        return;
      }
      if (msg.method && msg.method !== "ping" && msg.method !== "getInfo" && msg.method !== "listAllTabs") {
        notifyDesktopBridgeStatus(msg.method);
      }
      if (msg.id !== undefined && msg.id !== null) {
        const rawId = msg.id;
        const muxId = `${connId}:${String(rawId)}`;
        inflightToClient.set(muxId, { connId, rawId });
        const ok = writeToExtension({
          ...msg,
          id: muxId,
        });
        if (!ok) {
          inflightToClient.delete(muxId);
          writeToClient(sock, {
            jsonrpc: "2.0",
            id: rawId,
            error: { code: -32001, message: "Extension Native Messaging stdout closed" },
          });
        }
      } else {
        writeToExtension(msg);
      }
    },
    () => {
      try {
        sock.destroy();
      } catch {}
    },
  );

  sock.on("data", (chunk) => parser.push(chunk));

  const cleanupClient = () => {
    const had = clients.delete(connId);
    for (const [muxId, entry] of inflightToClient.entries()) {
      if (entry.connId === connId) {
        inflightToClient.delete(muxId);
      }
    }
    if (had) {
      notifyDesktopBridgeStatus("disconnected");
    }
  };

  sock.on("close", cleanupClient);
  sock.on("error", cleanupClient);
});

const prevUmask = process.umask(0o177);
try {
  server.listen(SOCK_PATH, () => {
    try {
      fs.chmodSync(SOCK_PATH, 0o600);
    } catch {}
  });
} finally {
  process.umask(prevUmask);
}

const stdinParser = new LengthPrefixedFrameParser(
  (msg) => {
    if (!msg || typeof msg !== "object") return;
    if (msg.method === "bridgeHello" && msg.params && typeof msg.params === "object") {
      cachedBridgeHello = { ...msg.params };
    }

    // 1. Extension Side Panel -> Native Host Agent RPC Request
    if (typeof msg.method === "string" && Object.hasOwn(extensionAgentRpcHandlers, msg.method)) {
      const reqId = msg.id;
      const handler = extensionAgentRpcHandlers[msg.method];
      Promise.resolve()
        .then(() => handler(msg.params || {}))
        .then((result) => {
          if (reqId !== undefined && reqId !== null) {
            writeToExtension({
              jsonrpc: "2.0",
              id: reqId,
              result,
            });
          }
        })
        .catch((err) => {
          if (reqId !== undefined && reqId !== null) {
            writeToExtension({
              jsonrpc: "2.0",
              id: reqId,
              error: {
                code: typeof err?.code === "number" ? err.code : -32000,
                message: err?.message || String(err),
              },
            });
          }
        });
      return;
    }

    // 2. Response from Extension to a multiplexed Unix socket MCP client request
    if (msg.id !== undefined && msg.id !== null && !msg.method) {
      const muxKey = String(msg.id);
      const route = inflightToClient.get(muxKey);
      if (route) {
        inflightToClient.delete(muxKey);
        const sock = clients.get(route.connId);
        if (sock) {
          writeToClient(sock, {
            ...msg,
            id: route.rawId,
          });
        }
      }
      return;
    }

    // 3. Extension-originated notification for Unix socket MCP clients
    if (msg.method) {
      broadcastNotification(msg);
    }
  },
  () => {
    shutdown(1);
  },
);

process.stdin.on("data", (chunk) => stdinParser.push(chunk));
process.stdin.on("end", () => shutdown(0));
process.stdin.on("close", () => shutdown(0));
process.stdin.on("error", () => shutdown(0));
process.stdout.on("error", () => shutdown(0));

function shutdown(code = 0) {
  if (shuttingDown) return;
  shuttingDown = true;
  acpBridge.shutdown();
  for (const [, entry] of inflightToClient.entries()) {
    const sock = clients.get(entry.connId);
    if (sock && !sock.destroyed) {
      writeToClient(sock, {
        jsonrpc: "2.0",
        id: entry.rawId,
        error: { code: -32002, message: "Native Messaging host shutting down" },
      });
    }
  }
  inflightToClient.clear();
  for (const sock of clients.values()) {
    try {
      sock.destroy();
    } catch {}
  }
  clients.clear();
  try {
    server.close();
  } catch {}
  try {
    fs.unlinkSync(SOCK_PATH);
  } catch {}
  process.exit(code);
}

process.on("SIGINT", () => shutdown(0));
process.on("SIGTERM", () => shutdown(0));
process.on("SIGHUP", () => shutdown(0));
process.on("exit", () => {
  try {
    fs.unlinkSync(SOCK_PATH);
  } catch {}
});
