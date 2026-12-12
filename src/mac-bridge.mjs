import { spawn, spawnSync } from "node:child_process";
import fs from "node:fs";
import net from "node:net";
import os from "node:os";
import path from "node:path";
import readline from "node:readline";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROJECT_ROOT = path.resolve(__dirname, "..");
const HELPER_BIN = path.join(PROJECT_ROOT, "bin", "mac-cua-helper");
const HELPER_SRC = path.join(PROJECT_ROOT, "native", "MacCUAHelper.swift");
export const DEFAULT_MAC_BRIDGE_SOCK_DIR =
  process.env.AG_MAC_BRIDGE_SOCK_DIR || "/tmp/antigravity-mac-bridge";

const BROWSER_BUNDLE_HINTS = [
  "com.brave.browser",
  "com.google.chrome",
  "com.microsoft.edgemac",
  "company.thebrowser.browser",
  "com.vivaldi.vivaldi",
  "com.operasoftware.opera",
  "org.chromium.chromium",
  "com.apple.safari",
];

const BROWSER_COMM_RE =
  /(?:^|\/)(?:Brave Browser|Google Chrome|Chromium|Microsoft Edge|Arc|Vivaldi|Opera|Safari)(?:\s|$|\/)/i;

let primaryHelperActive = false;
let tempHelperSeq = 0;
let bridgeInstanceSeq = 0;
let cachedIsBrowserProcess = null;

/**
 * Detect whether this process is descended from a consumer web browser
 * (e.g. Brave/Chrome Native Messaging -> agy acp -> computer-use MCP).
 * On macOS Sequoia+, browser-descended processes face Gatekeeper SIGKILL
 * on ad-hoc Mach-O helpers and inherit the browser's TCC identity rather
 * than Antigravity.app's Accessibility / Screen Recording permissions.
 */
export function isBrowserSpawnedProcess(env = process.env, { skipCache = false } = {}) {
  if (!skipCache && env === process.env && cachedIsBrowserProcess !== null) {
    return cachedIsBrowserProcess;
  }
  const bundleId = String(env?.__CFBundleIdentifier || "").toLowerCase();
  const xpcSvc = String(env?.XPC_SERVICE_NAME || "").toLowerCase();
  let detected = BROWSER_BUNDLE_HINTS.some(
    (hint) => bundleId.includes(hint) || xpcSvc.includes(hint),
  );

  if (!detected && env === process.env && process.platform === "darwin") {
    try {
      let curPid = process.ppid;
      for (let depth = 0; depth < 6 && curPid > 1; depth++) {
        const res = spawnSync("ps", ["-o", "ppid=,comm=", "-p", String(curPid)], {
          encoding: "utf8",
          timeout: 800,
        });
        if (res.status !== 0 || !res.stdout) break;
        const line = res.stdout.trim();
        const m = /^(\d+)\s+(.+)$/.exec(line);
        if (!m) break;
        const nextPpid = Number(m[1]);
        const comm = m[2];
        if (BROWSER_COMM_RE.test(comm)) {
          detected = true;
          break;
        }
        if (!Number.isFinite(nextPpid) || nextPpid <= 1 || nextPpid === curPid) break;
        curPid = nextPpid;
      }
    } catch {
      // Ignore ps lookup failures
    }
  }

  if (!skipCache && env === process.env) {
    cachedIsBrowserProcess = detected;
  }
  return detected;
}

function isPidAlive(pid) {
  if (!Number.isInteger(pid) || pid <= 0) return false;
  try {
    process.kill(pid, 0);
    return true;
  } catch (err) {
    return err?.code === "EPERM";
  }
}

function ensurePrivateSockDir(sockDir) {
  let stat = null;
  try {
    stat = fs.lstatSync(sockDir);
  } catch (err) {
    if (err?.code !== "ENOENT") throw err;
  }
  if (stat) {
    if (stat.isSymbolicLink() || !stat.isDirectory()) {
      throw new Error(`Unsafe MacBridge socket directory (not a real directory): ${sockDir}`);
    }
    if (typeof process.getuid === "function" && stat.uid !== process.getuid()) {
      throw new Error(`Unsafe MacBridge socket directory owner mismatch: ${sockDir}`);
    }
    try {
      fs.chmodSync(sockDir, 0o700);
    } catch {}
    return;
  }
  fs.mkdirSync(sockDir, { recursive: true, mode: 0o700 });
  try {
    fs.chmodSync(sockDir, 0o700);
  } catch {}
}

function listCandidateBridgeSockets(sockDir, selfSockPath = null) {
  if (!sockDir) return [];
  let stat;
  try {
    stat = fs.lstatSync(sockDir);
  } catch {
    return [];
  }
  if (stat.isSymbolicLink() || !stat.isDirectory()) return [];
  if (typeof process.getuid === "function" && stat.uid !== process.getuid()) return [];

  let entries;
  try {
    entries = fs.readdirSync(sockDir);
  } catch {
    return [];
  }

  const out = [];
  for (const name of entries) {
    const m = /^bridge-(\d+)(?:-\d+)?\.sock$/.exec(name);
    if (!m) continue;
    const pid = Number(m[1]);
    const fullPath = path.join(sockDir, name);
    if (selfSockPath && fullPath === selfSockPath) continue;
    let fstat;
    try {
      fstat = fs.lstatSync(fullPath);
    } catch {
      continue;
    }
    if (!fstat.isSocket()) continue;
    if (typeof process.getuid === "function" && fstat.uid !== process.getuid()) continue;
    if (!isPidAlive(pid)) {
      try {
        fs.unlinkSync(fullPath);
      } catch {}
      continue;
    }
    out.push({ path: fullPath, pid, mtimeMs: fstat.mtimeMs });
  }
  // Prefer oldest surviving primary daemon (e.g. Antigravity Desktop) first
  out.sort((a, b) => a.mtimeMs - b.mtimeMs || a.pid - b.pid);
  return out;
}

export function formatHelperExitError({
  code = null,
  signal = null,
  stderr = "",
  isBrowserHost = false,
} = {}) {
  const trimmedErr = String(stderr || "").trim();
  const stderrNote = trimmedErr ? ` — stderr: ${trimmedErr.slice(-400)}` : "";
  if (signal === "SIGKILL" && isBrowserHost) {
    return new Error(
      `MacCUAHelper was terminated by macOS Gatekeeper (signal=SIGKILL) when launched from a browser process. Open Antigravity Desktop (or reload MCP servers in Antigravity) so the Chrome/Brave Side Panel can route macOS desktop tools through Antigravity's trusted helper bridge.${stderrNote}`,
    );
  }
  if (signal) {
    return new Error(`MacCUAHelper exited unexpectedly (signal=${signal}${stderrNote})`);
  }
  return new Error(`MacCUAHelper exited unexpectedly (code=${code}${stderrNote})`);
}

/**
 * macOS `replayd` keys ScreenCaptureKit clients by `executablePath` when a CLI
 * helper has no bundle ID, causing concurrent `mac-cua-helper` processes (e.g.
 * an active IDE MCP server + a test run) to invalidate each other's XPC
 * connections. When another instance is already running, spawn an ephemeral
 * copy with a unique executable path so neither disrupts the other — EXCEPT
 * inside browser-descended processes, where writing a fresh Mach-O binary
 * stamps browser provenance and triggers macOS Gatekeeper SIGKILL.
 */
function acquireSpawnBinary({ allowTempCopy = true } = {}) {
  if (!allowTempCopy) {
    return {
      execPath: HELPER_BIN,
      isTempCopy: false,
      release: null,
    };
  }
  const existing = primaryHelperActive
    ? true
    : spawnSync("pgrep", ["-x", "mac-cua-helper"], { timeout: 1500 }).status === 0;
  if (!existing) {
    primaryHelperActive = true;
    return {
      execPath: HELPER_BIN,
      isTempCopy: false,
      release: () => {
        primaryHelperActive = false;
      },
    };
  }

  const tempBin = path.join(
    os.tmpdir(),
    `mac-cua-helper-${process.pid}-${++tempHelperSeq}`
  );
  try {
    fs.copyFileSync(HELPER_BIN, tempBin);
    fs.chmodSync(tempBin, 0o755);
    let cleaned = false;
    const cleanup = () => {
      if (cleaned) return;
      cleaned = true;
      process.removeListener("exit", cleanup);
      try {
        fs.unlinkSync(tempBin);
      } catch {
        // Ignore cleanup errors if already removed
      }
    };
    process.once("exit", cleanup);
    return { execPath: tempBin, isTempCopy: true, release: cleanup };
  } catch {
    return { execPath: HELPER_BIN, isTempCopy: false, release: null };
  }
}

export class MacBridge {
  /**
   * @param {{
   *   diffTracker: import("./diff.mjs").AXDiffTracker,
   *   socketDir?: string | null,
   *   enableBridgeServer?: boolean,
   *   allowRemoteBridge?: boolean,
   *   isBrowserHost?: boolean,
   *   localRequestHandler?: (method: string, params: Record<string, any>, timeoutMs: number) => Promise<any>,
   * }} opts
   */
  constructor({
    diffTracker,
    socketDir = DEFAULT_MAC_BRIDGE_SOCK_DIR,
    enableBridgeServer = false,
    allowRemoteBridge = true,
    isBrowserHost = isBrowserSpawnedProcess(),
    localRequestHandler = null,
  }) {
    this.diffTracker = diffTracker;
    this.instanceId = `${process.pid}-${++bridgeInstanceSeq}`;
    this.socketDir = socketDir || null;
    this.isBrowserHost = Boolean(isBrowserHost);
    this.allowRemoteBridge = Boolean(allowRemoteBridge && this.socketDir);
    this.localRequestHandler = typeof localRequestHandler === "function" ? localRequestHandler : null;
    this.disableTempCopy = this.isBrowserHost;
    /** @type {import("node:child_process").ChildProcessWithoutNullStreams | null} */
    this.proc = null;
    this.procIsTempCopy = false;
    this.procCompletedCount = 0;
    this.nextId = 1;
    /** @type {Map<number, { resolve: Function, reject: Function, timer: NodeJS.Timeout }>} */
    this.pending = new Map();
    /** @type {Promise<void>} */
    this.pasteMutex = Promise.resolve();

    // Shared local Unix socket bridge (server for trusted non-browser hosts; client for peers/Side Panel)
    /** @type {import("node:net").Server | null} */
    this.bridgeServer = null;
    this.bridgeSockPath = null;
    /** @type {Promise<string | null> | null} */
    this.bridgeReadyPromise = null;
    /** @type {Set<import("node:net").Socket>} */
    this.bridgeServerClients = new Set();
    this._bridgeCleanupFn = null;

    /** @type {{ socket: import("node:net").Socket, sockPath: string, peerPid: number, pending: Map<number, { resolve: Function, reject: Function, timer: NodeJS.Timeout }>, nextId: number } | null} */
    this.remoteConn = null;
    /** @type {Promise<any> | null} */
    this._connectRemotePromise = null;

    if (enableBridgeServer && !this.isBrowserHost && this.socketDir && process.env.AG_MAC_BRIDGE_DISABLE_SERVER !== "1") {
      this.startBridgeServer();
    }
  }

  startBridgeServer() {
    if (this.bridgeServer || !this.socketDir) return this.bridgeSockPath;
    try {
      ensurePrivateSockDir(this.socketDir);
      // Opportunistically prune dead sockets before binding
      listCandidateBridgeSockets(this.socketDir);
      const sockPath = path.join(this.socketDir, `bridge-${this.instanceId}.sock`);
      try {
        fs.unlinkSync(sockPath);
      } catch {}

      const server = net.createServer((clientSock) => {
        this.bridgeServerClients.add(clientSock);
        const rl = readline.createInterface({ input: clientSock, crlfDelay: Infinity });
        rl.on("line", (line) => {
          const trimmed = line.trim();
          if (!trimmed) return;
          let msg;
          try {
            msg = JSON.parse(trimmed);
          } catch {
            return;
          }
          const reqId = msg?.id;
          const method = String(msg?.method || "");
          const params = msg?.params && typeof msg.params === "object" ? msg.params : {};
          const timeoutMs = Number.isFinite(Number(msg?.timeoutMs)) ? Math.max(1000, Number(msg.timeoutMs)) : 15000;

          const sendReply = (payload) => {
            if (clientSock.destroyed || !clientSock.writable) return;
            try {
              clientSock.write(JSON.stringify(payload) + "\n");
            } catch {}
          };

          if (method === "__bridge_hello") {
            sendReply({
              id: reqId,
              ok: true,
              result: {
                pid: process.pid,
                instanceId: this.instanceId,
                helperPath: HELPER_BIN,
                isBrowserHost: this.isBrowserHost,
                helperRunning: Boolean(this.proc && !this.proc.killed && this.proc.exitCode === null),
              },
            });
            return;
          }

          const runLocal = () => this.requestLocal(method, params, timeoutMs);
          const execPromise =
            method === "perform_action" && String(params?.action ?? "").toLowerCase() === "paste"
              ? (() => {
                  const run = this.pasteMutex.then(runLocal, runLocal);
                  this.pasteMutex = run.then(
                    () => {},
                    () => {},
                  );
                  return run;
                })()
              : runLocal();

          execPromise.then(
            (result) => sendReply({ id: reqId, ok: true, result }),
            (err) => sendReply({ id: reqId, ok: false, error: err?.message || String(err) }),
          );
        });
        const cleanupClient = () => {
          this.bridgeServerClients.delete(clientSock);
          try {
            rl.close();
          } catch {}
        };
        clientSock.on("close", cleanupClient);
        clientSock.on("error", cleanupClient);
      });

      let resolveReady;
      this.bridgeReadyPromise = new Promise((r) => {
        resolveReady = r;
      });

      server.on("error", () => {
        // Non-fatal: bridge server is an optimization/multiplexer; local calls still work
        if (this.bridgeServer === server) {
          this.bridgeServer = null;
          this.bridgeSockPath = null;
        }
        resolveReady?.(null);
      });

      server.listen(sockPath, () => {
        try {
          fs.chmodSync(sockPath, 0o600);
        } catch {}
        resolveReady?.(sockPath);
      });
      server.unref();

      const cleanupOnExit = () => {
        try {
          if (this.bridgeSockPath) fs.unlinkSync(this.bridgeSockPath);
        } catch {}
      };
      this._bridgeCleanupFn = cleanupOnExit;
      process.once("exit", cleanupOnExit);

      this.bridgeServer = server;
      this.bridgeSockPath = sockPath;
      return sockPath;
    } catch {
      return null;
    }
  }

  async probeRemoteSocket(sockPath, timeoutMs = 800) {
    return new Promise((resolve) => {
      let settled = false;
      const sock = net.createConnection(sockPath);
      const rl = readline.createInterface({ input: sock, crlfDelay: Infinity });
      const fail = () => {
        if (settled) return;
        settled = true;
        clearTimeout(timer);
        try {
          rl.close();
        } catch {}
        try {
          sock.destroy();
        } catch {}
        resolve(null);
      };
      const timer = setTimeout(fail, timeoutMs);

      sock.on("error", fail);
      sock.on("close", fail);

      sock.on("connect", () => {
        try {
          sock.write(JSON.stringify({ id: 0, method: "__bridge_hello", params: {} }) + "\n");
        } catch {
          fail();
        }
      });

      rl.once("line", (line) => {
        if (settled) return;
        let msg;
        try {
          msg = JSON.parse(line.trim());
        } catch {
          fail();
          return;
        }
        const info = msg?.ok ? msg.result : null;
        if (!info || info.isBrowserHost || info.helperPath !== HELPER_BIN || info.instanceId === this.instanceId) {
          fail();
          return;
        }
        settled = true;
        clearTimeout(timer);
        sock.removeListener("error", fail);
        sock.removeListener("close", fail);
        sock.unref();
        resolve({ sock, rl, sockPath, info });
      });
    });
  }

  async ensureRemoteConnection() {
    if (!this.allowRemoteBridge || !this.socketDir) return null;
    if (this.remoteConn && !this.remoteConn.socket.destroyed) {
      return this.remoteConn;
    }
    if (this._connectRemotePromise) {
      return this._connectRemotePromise;
    }
    this._connectRemotePromise = (async () => {
      try {
        const candidates = listCandidateBridgeSockets(this.socketDir, this.bridgeSockPath);
        if (candidates.length === 0) return null;

        let chosen = null;
        for (const cand of candidates) {
          const probed = await this.probeRemoteSocket(cand.path);
          if (!probed) continue;
          if (!chosen) {
            chosen = probed;
            if (probed.info.helperRunning) break;
          } else if (probed.info.helperRunning && !chosen.info.helperRunning) {
            try {
              chosen.rl.close();
              chosen.sock.destroy();
            } catch {}
            chosen = probed;
            break;
          } else {
            try {
              probed.rl.close();
              probed.sock.destroy();
            } catch {}
          }
        }
        if (!chosen) return null;

        const conn = {
          socket: chosen.sock,
          rl: chosen.rl,
          sockPath: chosen.sockPath,
          peerPid: chosen.info.pid,
          pending: new Map(),
          nextId: 1,
        };

        chosen.rl.on("line", (line) => {
          const trimmed = line.trim();
          if (!trimmed) return;
          let msg;
          try {
            msg = JSON.parse(trimmed);
          } catch {
            return;
          }
          const id = msg?.id;
          if (id == null) return;
          const entry = conn.pending.get(id);
          if (!entry) return;
          conn.pending.delete(id);
          clearTimeout(entry.timer);
          if (msg.ok) {
            entry.resolve(msg.result);
          } else {
            entry.reject(new Error(msg.error || "MacCUAHelper remote bridge request failed"));
          }
        });

        const onDrop = (err) => {
          if (this.remoteConn === conn) {
            this.remoteConn = null;
          }
          try {
            conn.rl.close();
          } catch {}
          const dropErr =
            err instanceof Error
              ? err
              : new Error("MacCUAHelper shared bridge connection closed");
          for (const [, p] of conn.pending) {
            clearTimeout(p.timer);
            p.reject(dropErr);
          }
          conn.pending.clear();
        };

        chosen.sock.on("error", onDrop);
        chosen.sock.on("close", () => onDrop());
        this.remoteConn = conn;
        return conn;
      } finally {
        this._connectRemotePromise = null;
      }
    })();
    return this._connectRemotePromise;
  }

  requestViaRemote(conn, method, params, timeoutMs) {
    const id = conn.nextId++;
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        conn.pending.delete(id);
        reject(new Error(`MacCUAHelper '${method}' timed out after ${timeoutMs}ms (via shared bridge)`));
      }, timeoutMs);
      conn.pending.set(id, { resolve, reject, timer });
      try {
        conn.socket.write(JSON.stringify({ id, method, params, timeoutMs }) + "\n");
      } catch (err) {
        conn.pending.delete(id);
        clearTimeout(timer);
        reject(err);
      }
    });
  }

  ensureBinary() {
    let needsBuild = !fs.existsSync(HELPER_BIN);
    if (!needsBuild && this.isBrowserHost) {
      // Never rebuild or mutate Mach-O metadata from a browser process tree
      try {
        fs.accessSync(HELPER_BIN, fs.constants.X_OK);
        return;
      } catch {}
    }

    if (!needsBuild && fs.existsSync(HELPER_SRC)) {
      try {
        const srcMtime = fs.statSync(HELPER_SRC).mtimeMs;
        const binMtime = fs.statSync(HELPER_BIN).mtimeMs;
        if (srcMtime > binMtime + 1000) {
          const check = spawnSync("swiftc", ["--version"], { encoding: "utf8", timeout: 5000 });
          if (check.status === 0) {
            needsBuild = true;
          }
        }
      } catch {}
    }

    if (needsBuild) {
      fs.mkdirSync(path.dirname(HELPER_BIN), { recursive: true });
      const res = spawnSync(
        "swiftc",
        ["-O", "-swift-version", "5", "-parse-as-library", "-framework", "IOKit", HELPER_SRC, "-o", HELPER_BIN],
        { encoding: "utf8", timeout: 90000 },
      );
      if (res.status !== 0 && !fs.existsSync(HELPER_BIN)) {
        throw new Error(
          `Failed to compile MacCUAHelper.swift: ${res.stderr || res.error?.message || "swiftc failed (install Xcode Command Line Tools via: xcode-select --install)"}`,
        );
      }
      try {
        fs.chmodSync(HELPER_BIN, 0o755);
        spawnSync("xattr", ["-dr", "com.apple.quarantine", HELPER_BIN], { timeout: 3000 });
        spawnSync("codesign", ["--force", "--sign", "-", HELPER_BIN], { timeout: 5000 });
      } catch {}
      return;
    }

    try {
      fs.accessSync(HELPER_BIN, fs.constants.X_OK);
    } catch {
      try {
        fs.chmodSync(HELPER_BIN, 0o755);
      } catch {}
    }
    try {
      const qCheck = spawnSync("xattr", ["-p", "com.apple.quarantine", HELPER_BIN], {
        encoding: "utf8",
        timeout: 2000,
      });
      if (qCheck.status === 0) {
        spawnSync("xattr", ["-d", "com.apple.quarantine", HELPER_BIN], { timeout: 3000 });
      }
    } catch {}
  }

  ensureProcess() {
    if (this.proc && !this.proc.killed && this.proc.exitCode === null) {
      return this.proc;
    }
    this.ensureBinary();
    const { execPath, isTempCopy, release } = acquireSpawnBinary({
      allowTempCopy: !this.disableTempCopy,
    });
    let child;
    try {
      child = spawn(execPath, [], {
        stdio: ["pipe", "pipe", "pipe"],
      });
    } catch (err) {
      release?.();
      throw err;
    }
    this.proc = child;
    this.procIsTempCopy = Boolean(isTempCopy);
    this.procCompletedCount = 0;

    let stderrBuf = "";
    child.stderr.on("data", (chunk) => {
      stderrBuf += chunk.toString("utf8");
      if (stderrBuf.length > 2048) {
        stderrBuf = stderrBuf.slice(-2048);
      }
    });

    const rl = readline.createInterface({ input: child.stdout, crlfDelay: Infinity });
    rl.on("line", (line) => {
      const trimmed = line.trim();
      if (!trimmed) return;
      let msg;
      try {
        msg = JSON.parse(trimmed);
      } catch {
        return;
      }
      const id = msg.id;
      if (id == null) return;
      const entry = this.pending.get(id);
      if (!entry) return;
      this.pending.delete(id);
      clearTimeout(entry.timer);
      if (this.proc === child) {
        this.procCompletedCount++;
      }
      if (msg.ok) {
        entry.resolve(msg.result);
      } else {
        entry.reject(new Error(msg.error || "MacCUAHelper request failed"));
      }
    });

    const failPending = (err) => {
      release?.();
      try {
        rl.close();
      } catch {}
      if (this.proc === child) {
        this.proc = null;
      }
      for (const [, p] of this.pending) {
        clearTimeout(p.timer);
        p.reject(err);
      }
      this.pending.clear();
    };

    child.on("error", (err) => {
      failPending(err instanceof Error ? err : new Error(String(err)));
    });
    child.on("exit", (code, signal) => {
      const err = formatHelperExitError({
        code,
        signal,
        stderr: stderrBuf,
        isBrowserHost: this.isBrowserHost,
      });
      err.exitCode = code;
      err.signal = signal;
      err.wasTempCopy = Boolean(isTempCopy);
      err.completedCount = this.procCompletedCount;
      failPending(err);
    });
    return child;
  }

  /**
   * Execute a request directly against this process's local MacCUAHelper child
   * (never routes to a remote socket — prevents any routing loops).
   */
  async requestLocal(method, params = {}, timeoutMs = 15000, { _retriedDirect = false } = {}) {
    if (this.localRequestHandler) {
      return this.localRequestHandler(method, params, timeoutMs);
    }
    const child = this.ensureProcess();
    const id = this.nextId++;
    try {
      return await new Promise((resolve, reject) => {
        const timer = setTimeout(() => {
          this.pending.delete(id);
          reject(new Error(`MacCUAHelper '${method}' timed out after ${timeoutMs}ms`));
        }, timeoutMs);
        this.pending.set(id, { resolve, reject, timer });
        try {
          child.stdin.write(JSON.stringify({ id, method, params }) + "\n");
        } catch (err) {
          this.pending.delete(id);
          clearTimeout(timer);
          reject(err);
        }
      });
    } catch (err) {
      // Self-heal: if an ephemeral copied binary was killed by Gatekeeper/SIGKILL before
      // answering any request, disable temp copying and retry once using HELPER_BIN directly.
      if (!_retriedDirect && err?.wasTempCopy && err?.completedCount === 0 && err?.signal === "SIGKILL") {
        this.disableTempCopy = true;
        return this.requestLocal(method, params, timeoutMs, { _retriedDirect: true });
      }
      throw err;
    }
  }

  /**
   * @param {string} method
   * @param {Record<string, any>} [params]
   * @param {number} [timeoutMs]
   */
  async request(method, params = {}, timeoutMs = 15000) {
    // If we already own a healthy local helper (or injected mock handler), stay local
    if (this.localRequestHandler || (this.proc && !this.proc.killed && this.proc.exitCode === null)) {
      return this.requestLocal(method, params, timeoutMs);
    }

    // Prefer routing through a live trusted non-browser MacBridge peer (e.g. Antigravity Desktop)
    // to avoid Gatekeeper SIGKILL in browser-descended processes, avoid replayd XPC collisions,
    // and inherit Antigravity.app's Accessibility & Screen Recording permissions seamlessly.
    if (this.allowRemoteBridge) {
      const conn = await this.ensureRemoteConnection();
      if (conn) {
        return this.requestViaRemote(conn, method, params, timeoutMs);
      }
    }

    return this.requestLocal(method, params, timeoutMs);
  }

  async checkPermissions() {
    return this.request("check_permissions", {});
  }

  async requestPermissions(opts = {}) {
    return this.request("request_permissions", opts);
  }

  async getDisplays() {
    const res = await this.request("get_displays", {});
    return res.displays ?? [];
  }

  async listApps({ runningOnly = false } = {}) {
    const res = await this.request("list_apps", { runningOnly });
    return res.apps ?? [];
  }

  async launchApp({ app, activate = false, timeoutMs = 8000 }) {
    if (typeof app !== "string" || !app.trim()) {
      throw new TypeError("launch_app requires a non-empty 'app' name, bundleId, or path");
    }
    return this.request("launch_app", { app: app.trim(), activate: Boolean(activate), timeoutMs }, timeoutMs + 3000);
  }

  async listWindows({ app, includeMinimized = true } = {}) {
    const res = await this.request("list_windows", {
      ...(app ? { app } : {}),
      includeMinimized: Boolean(includeMinimized),
    });
    return res.windows ?? [];
  }

  /**
   * Manage multiple windows in one shot: supports explicit per-window operations
   * AND automatic multi-window layout presets (`tile_left_right`, `tile_grid`, `quadrants`,
   * `cascade`, `maximize`, `center`, `left_half`, `right_half`, `top_half`, `bottom_half`).
   */
  async manageWindows({
    operations = [],
    layout,
    targets = [],
    displayIndex = 0,
    gap = 8,
    activate = false,
  } = {}) {
    const ops = Array.isArray(operations) ? [...operations] : [];

    if (layout) {
      const displays = await this.getDisplays();
      const display = displays[displayIndex] ?? displays[0];
      if (!display) {
        throw new Error("No active display found for window layout");
      }
      const vf = display.visibleFrame;

      // Resolve target windows if specified, or error clearly if empty
      let resolvedTargets = [];
      if (Array.isArray(targets) && targets.length > 0) {
        const allWins = await this.listWindows({ includeMinimized: true });
        for (const t of targets) {
          if (typeof t === "number") {
            const found = allWins.find((w) => w.id === t);
            if (found) resolvedTargets.push({ windowId: found.id });
            else resolvedTargets.push({ windowId: t });
          } else if (typeof t === "string") {
            resolvedTargets.push({ app: t });
          } else if (t && typeof t === "object") {
            resolvedTargets.push({
              ...(t.windowId != null ? { windowId: Number(t.windowId) } : {}),
              ...(t.app ? { app: String(t.app) } : {}),
              ...(t.windowTitle ? { windowTitle: String(t.windowTitle) } : {}),
            });
          }
        }
      }

      if (resolvedTargets.length === 0) {
        throw new TypeError(`Layout '${layout}' requires at least one target in 'targets' (window IDs or app names)`);
      }

      const g = Math.max(0, Number(gap) || 0);
      const boxes = computeLayoutBoxes(layout, resolvedTargets.length, vf, g);

      for (let i = 0; i < resolvedTargets.length; i++) {
        const b = boxes[i];
        ops.push({
          ...resolvedTargets[i],
          action: "set_bounds",
          x: b.x,
          y: b.y,
          width: b.width,
          height: b.height,
        });
        if (activate) {
          ops.push({
            ...resolvedTargets[i],
            action: "raise",
          });
        }
      }
    }

    if (ops.length === 0) {
      throw new TypeError("manage_windows requires a non-empty 'operations' array or a 'layout' with 'targets'");
    }

    const res = await this.request("manage_windows", { operations: ops });
    return res.results ?? [];
  }

  /**
   * Capture indexed AX accessibility tree (+ optional screenshot) for an app or window.
   */
  async getWindowState({
    windowId,
    app,
    windowTitle,
    autoLaunch = true,
    includeScreenshot = false,
    includeCursor = false,
    disableDiff = false,
    maxDepth = 28,
    maxElements = 600,
  } = {}) {
    const raw = await this.request(
      "get_window_state",
      {
        ...(windowId != null ? { windowId: Number(windowId) } : {}),
        ...(app ? { app: String(app) } : {}),
        ...(windowTitle ? { windowTitle: String(windowTitle) } : {}),
        autoLaunch: Boolean(autoLaunch),
        includeScreenshot: Boolean(includeScreenshot),
        includeCursor: Boolean(includeCursor),
        maxDepth,
        maxElements,
      },
      20000,
    );

    const diffKey = `mac:win:${raw.windowId}`;
    const formatted = this.diffTracker.format(diffKey, raw.tree, {
      disableDiffing: Boolean(disableDiff),
    });

    return {
      ...raw,
      fullTree: raw.tree,
      stateText: formatted.text,
      isDiff: formatted.isDiff,
      unchanged: formatted.unchanged,
    };
  }

  /**
   * Capture screenshot only for a window (marks AX diff tracker per Codex rule).
   */
  async getWindowScreenshot({ windowId, app, windowTitle, includeCursor = false, maxDepth = 28, maxElements = 600 } = {}) {
    const raw = await this.request(
      "get_window_state",
      {
        ...(windowId != null ? { windowId: Number(windowId) } : {}),
        ...(app ? { app: String(app) } : {}),
        ...(windowTitle ? { windowTitle: String(windowTitle) } : {}),
        autoLaunch: false,
        includeScreenshot: true,
        screenshotOnly: true,
        includeCursor: Boolean(includeCursor),
        maxDepth,
        maxElements,
        preserveElementCache: true,
      },
      20000,
    );
    this.diffTracker.markScreenshotOnly(`mac:win:${raw.windowId}`);
    if (!raw.screenshot) {
      throw new Error(`Failed to capture screenshot for window ${raw.windowId}`);
    }
    return {
      windowId: raw.windowId,
      window: raw.window,
      screenshot: raw.screenshot,
      ...(raw.cursor ? { cursor: raw.cursor } : {}),
    };
  }

  /**
   * Perform an input/AX action on a macOS app or specific window.
   */
  async performAction(params) {
    if (!params || typeof params !== "object") {
      throw new TypeError("performAction requires an options object");
    }
    const action = String(params.action ?? "").toLowerCase();
    if (!action) {
      throw new TypeError("performAction requires 'action'");
    }

    const execute = () => this.request("perform_action", params, 20000);

    if (action === "paste") {
      // Serialize clipboard operations so parallel batch pastes never clobber NSPasteboard
      const run = this.pasteMutex.then(execute, execute);
      this.pasteMutex = run.then(
        () => {},
        () => {},
      );
      return run;
    }

    return execute();
  }

  /**
   * Inspect, move, highlight, hide, clear, or configure per-window macOS virtual cursors.
   */
  async cursorControl(params = {}) {
    if (!params || typeof params !== "object") {
      throw new TypeError("cursorControl requires an options object");
    }
    return this.request("cursor_control", params, 15000);
  }

  close() {
    if (this.proc && !this.proc.killed) {
      this.proc.kill("SIGTERM");
      this.proc = null;
    }
    if (this.remoteConn) {
      const conn = this.remoteConn;
      this.remoteConn = null;
      try {
        conn.rl.close();
      } catch {}
      try {
        conn.socket.destroy();
      } catch {}
      for (const [, p] of conn.pending) {
        clearTimeout(p.timer);
        p.reject(new Error("MacBridge closed"));
      }
      conn.pending.clear();
    }
    for (const clientSock of this.bridgeServerClients) {
      try {
        clientSock.destroy();
      } catch {}
    }
    this.bridgeServerClients.clear();
    if (this.bridgeServer) {
      try {
        this.bridgeServer.close();
      } catch {}
      this.bridgeServer = null;
    }
    if (this._bridgeCleanupFn) {
      process.removeListener("exit", this._bridgeCleanupFn);
      this._bridgeCleanupFn = null;
    }
    if (this.bridgeSockPath) {
      try {
        fs.unlinkSync(this.bridgeSockPath);
      } catch {}
      this.bridgeSockPath = null;
    }
  }
}

function computeLayoutBoxes(layout, count, vf, gap) {
  const x0 = vf.x + gap;
  const y0 = vf.y + gap;
  const availW = Math.max(200, vf.width - gap * 2);
  const availH = Math.max(150, vf.height - gap * 2);
  const mode = String(layout).toLowerCase();

  if (mode === "maximize" || mode === "fullscreen_visible") {
    return Array.from({ length: count }, () => ({ x: x0, y: y0, width: availW, height: availH }));
  }
  if (mode === "center") {
    const w = Math.round(availW * 0.72);
    const h = Math.round(availH * 0.78);
    const cx = Math.round(x0 + (availW - w) / 2);
    const cy = Math.round(y0 + (availH - h) / 2);
    return Array.from({ length: count }, () => ({ x: cx, y: cy, width: w, height: h }));
  }
  if (mode === "left_half") {
    const w = Math.floor((availW - gap) / 2);
    return Array.from({ length: count }, () => ({ x: x0, y: y0, width: w, height: availH }));
  }
  if (mode === "right_half") {
    const w = Math.floor((availW - gap) / 2);
    return Array.from({ length: count }, () => ({ x: x0 + w + gap, y: y0, width: w, height: availH }));
  }
  if (mode === "top_half") {
    const h = Math.floor((availH - gap) / 2);
    return Array.from({ length: count }, () => ({ x: x0, y: y0, width: availW, height: h }));
  }
  if (mode === "bottom_half") {
    const h = Math.floor((availH - gap) / 2);
    return Array.from({ length: count }, () => ({ x: x0, y: y0 + h + gap, width: availW, height: h }));
  }
  if (mode === "tile_left_right" || mode === "columns") {
    const cols = Math.max(1, count);
    const colW = Math.floor((availW - gap * (cols - 1)) / cols);
    return Array.from({ length: count }, (_, i) => ({
      x: x0 + i * (colW + gap),
      y: y0,
      width: colW,
      height: availH,
    }));
  }
  if (mode === "quadrants") {
    const halfW = Math.floor((availW - gap) / 2);
    const halfH = Math.floor((availH - gap) / 2);
    const slots = [
      { x: x0, y: y0, width: halfW, height: halfH },
      { x: x0 + halfW + gap, y: y0, width: halfW, height: halfH },
      { x: x0, y: y0 + halfH + gap, width: halfW, height: halfH },
      { x: x0 + halfW + gap, y: y0 + halfH + gap, width: halfW, height: halfH },
    ];
    return Array.from({ length: count }, (_, i) => slots[i % 4]);
  }
  if (mode === "cascade") {
    const step = 34;
    const w = Math.max(360, Math.round(availW * 0.65));
    const h = Math.max(280, Math.round(availH * 0.70));
    return Array.from({ length: count }, (_, i) => ({
      x: Math.min(x0 + i * step, x0 + availW - w),
      y: Math.min(y0 + i * step, y0 + availH - h),
      width: w,
      height: h,
    }));
  }
  if (mode === "tile_grid" || mode === "grid") {
    const cols = Math.ceil(Math.sqrt(count));
    const rows = Math.ceil(count / cols);
    const cellW = Math.floor((availW - gap * (cols - 1)) / cols);
    const cellH = Math.floor((availH - gap * (rows - 1)) / rows);
    return Array.from({ length: count }, (_, i) => {
      const r = Math.floor(i / cols);
      const c = i % cols;
      return {
        x: x0 + c * (cellW + gap),
        y: y0 + r * (cellH + gap),
        width: cellW,
        height: cellH,
      };
    });
  }

  throw new TypeError(
    `Unknown window layout '${layout}'. Supported: tile_left_right, tile_grid, quadrants, cascade, maximize, center, left_half, right_half, top_half, bottom_half`,
  );
}
