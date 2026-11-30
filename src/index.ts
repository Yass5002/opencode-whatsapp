import fs from "node:fs"
import path from "node:path"
import os from "node:os"
import { spawn } from "node:child_process"
import { pathToFileURL } from "node:url"
import {
  makeWASocket,
  useMultiFileAuthState,
  DisconnectReason,
  fetchLatestBaileysVersion,
  Browsers,
  downloadMediaMessage,
} from "@whiskeysockets/baileys"
import QRCode from "qrcode"
import pino from "pino"

const DATA_DIR = path.join(os.homedir(), ".local", "share", "opencode", "whatsapp")
const AUTH_DIR = path.join(DATA_DIR, "auth")
const MEDIA_DIR = path.join(DATA_DIR, "media")
const SESSIONS_DIR = path.join(DATA_DIR, "sessions")
const QR_PNG_PATH = path.join(DATA_DIR, "qr.png")
const QR_HTML_PATH = path.join(DATA_DIR, "qr.html")
const STATUS_PATH = path.join(DATA_DIR, "status.json")
const LOG_PATH = path.join(DATA_DIR, "bridge.log")
const TARGET_PATH = path.join(DATA_DIR, "target.txt")
const QUIET_PATH = path.join(DATA_DIR, "quiet.txt")
const ALLOWED_JIDS_PATH = path.join(DATA_DIR, "allowed-jids.txt")
// Only sessions created by WhatsApp are registered here. Nothing from the CLI
// side can enter the bridge because there is no global event/hook subscription.
const WA_SESSIONS_PATH = path.join(DATA_DIR, "wa-sessions.json")
// Template for new session workspaces; copied into each session's AGENTS.md.
const AGENTS_TEMPLATE_PATH = path.join(DATA_DIR, "AGENTS.md")
const SESSION_FOLDERS_PATH = path.join(DATA_DIR, "session-folders.json")
const PROMPT_POLL_MS = 2500

const BOT_PREFIX = ""
const BRIDGE_VERSION = 33

function ensureDirs() {
  fs.mkdirSync(DATA_DIR, { recursive: true })
  fs.mkdirSync(AUTH_DIR, { recursive: true })
  fs.mkdirSync(MEDIA_DIR, { recursive: true })
  fs.mkdirSync(SESSIONS_DIR, { recursive: true })
}

function logLine(msg: string) {
  try {
    ensureDirs()
    const line = `[${new Date().toISOString()}] ${msg}\n`
    fs.appendFileSync(LOG_PATH, line, "utf8")
  } catch {
    // ignore logging errors
  }
}

function writeStatus(status: Record<string, unknown>) {
  try {
    ensureDirs()
    fs.writeFileSync(
      STATUS_PATH,
      JSON.stringify({ updatedAt: new Date().toISOString(), ...status }, null, 2),
      "utf8",
    )
  } catch {
    // ignore status write errors
  }
}

function normalizeJid(jid?: string | null): string | undefined {
  if (!jid) return undefined
  return jid.replace(/:\d+@/, "@")
}

const NAME_ADJECTIVES = [
  "bold", "brave", "bright", "calm", "clever", "eager", "gentle", "happy",
  "keen", "lively", "lucid", "merry", "nimble", "proud", "quick", "quiet",
  "swift", "vivid", "warm", "wise", "quiet", "silver", "sunny", "wild",
]
const NAME_NOUNS = [
  "otter", "falcon", "panda", "lynx", "comet", "river", "forest", "ember",
  "quartz", "willow", "harbor", "meadow", "cedar", "orbit", "lantern", "pebble",
  "sable", "thistle", "vapor", "walnut", "dolphin", "raven", "maple", "coral",
]

function generateSessionName(taken: Set<string>): string {
  for (let attempt = 0; attempt < 60; attempt++) {
    const adj = NAME_ADJECTIVES[Math.floor(Math.random() * NAME_ADJECTIVES.length)]
    const noun = NAME_NOUNS[Math.floor(Math.random() * NAME_NOUNS.length)]
    const num = Math.floor(Math.random() * 900) + 100
    const name = `${adj}-${noun}-${num}`
    if (!taken.has(name) && !fs.existsSync(path.join(SESSIONS_DIR, name))) return name
  }
  return `session-${Date.now().toString(36)}`
}

interface FormFieldOption {
  value: string
  label: string
  description?: string
}

interface FormField {
  key: string
  title?: string
  description?: string
  type: string
  options?: FormFieldOption[]
  multiple?: boolean
}

interface PendingForm {
  kind: "form"
  formID: string
  sessionID: string
  dir: string
  title: string
  fields: FormField[]
  currentFieldIndex: number
  answers: Record<string, unknown>
  ctx: any
  createdAt: number
}

interface PendingPermission {
  kind: "permission"
  requestID: string
  sessionID: string
  dir: string
  action: string
  resources: string[]
  ctx: any
  createdAt: number
}

type PendingItem = PendingForm | PendingPermission

class WhatsAppBridge {
  sock: any = null
  connecting = false
  connected = false
  selfPhoneJid?: string
  selfLidJid?: string
  targetJidOverride?: string
  contexts = new Map<string, any>()
  waSessionIDs = new Set<string>()
  sessionFolders = new Map<string, string>()
  promptPollTimer?: ReturnType<typeof setInterval>
  pollInFlight = false
  recentSessions = new Set<string>()
  sentMessageIds = new Set<string>()
  receivedMessageIDs = new Set<string>()
  notifiedIds = new Set<string>()
  pendingQueue: PendingItem[] = []
  reconnectTimer?: ReturnType<typeof setTimeout>
  version = BRIDGE_VERSION
  generation: number = 0
  pruneTimer?: ReturnType<typeof setInterval>
  chatChain: Promise<void> = Promise.resolve()
  chatActive = new Map<string, number>()
  doneNotified = new Map<string, number>()
  doneEvents = new Set<string>()
  inboxTimer?: ReturnType<typeof setInterval>
  activeSessionID?: string
  lastList: string[] = []
  freeModels: Array<{ id: string; providerID: string; name: string; variant?: string }> = []

  startInboxLoop() {
    if (this.inboxTimer) return
    this.inboxTimer = setInterval(() => {
      if (this.isStale()) {
        if (this.inboxTimer) clearInterval(this.inboxTimer)
        this.inboxTimer = undefined
        return
      }
      try {
        const outbox = path.join(DATA_DIR, "outbox.txt")
        if (fs.existsSync(outbox)) {
          const text = fs.readFileSync(outbox, "utf8").trim()
          fs.rmSync(outbox, { force: true })
          if (text) {
            logLine(`Outbox message: "${text}"`)
            void this.sendMessage(text)
          }
        }
      } catch {
        // ignore
      }
      try {
        const file = path.join(DATA_DIR, "inbox.txt")
        if (!fs.existsSync(file)) return
        const text = fs.readFileSync(file, "utf8").trim()
        fs.rmSync(file, { force: true })
        if (!text) return
        logLine(`Inbox message: "${text}"`)
        void this.handleIncomingText(text)
      } catch {
        // ignore
      }
    }, 4000)
  }

  // Isolation is enforced here: no global event stream or tool hook is used.
  // Only sessions created by WhatsApp are ever polled for prompts.
  startPromptPollLoop() {
    if (this.promptPollTimer) return
    this.promptPollTimer = setInterval(() => {
      if (this.isStale()) {
        if (this.promptPollTimer) clearInterval(this.promptPollTimer)
        this.promptPollTimer = undefined
        return
      }
      void this.pollWASessions()
    }, PROMPT_POLL_MS)
  }

  pollContext(): any {
    return this.resolveCtx(this.sessionFolders.get(this.activeSessionID || "")) || this.contexts.values().next().value
  }

  async pollWASessions(): Promise<void> {
    if (this.pollInFlight) return
    this.pollInFlight = true
    const ctx = this.pollContext()
    try {
      for (const sessionID of this.waSessionIDs) {
        await this.pollForms(sessionID, ctx)
        await this.pollPermissions(sessionID, ctx)
      }
    } catch (err: any) {
      logLine(`Prompt poll error: ${err?.message || err}`)
    } finally {
      this.pollInFlight = false
    }
  }

  async pollForms(sessionID: string, ctx: any): Promise<void> {
    const result = await this.runCliJson(`/api/session/${sessionID}/form`)
    const forms = Array.isArray(result?.data) ? result.data : Array.isArray(result) ? result : []
    const liveIDs = new Set<string>()
    for (const form of forms) {
      if (!form?.id) continue
      liveIDs.add(form.id)
      if (ctx) await this.handleFormCreated(form, ctx)
    }
    for (const item of [...this.pendingQueue]) {
      if (item.kind === "form" && item.sessionID === sessionID && !liveIDs.has(item.formID)) {
        this.removePendingForm(item.formID)
      }
    }
  }

  async pollPermissions(sessionID: string, ctx: any): Promise<void> {
    const result = await this.runCliJson(`/api/session/${sessionID}/permission`)
    const list = Array.isArray(result?.data) ? result.data : Array.isArray(result) ? result : []
    const liveIDs = new Set<string>()
    for (const perm of list) {
      if (!perm?.id) continue
      liveIDs.add(perm.id)
      if (ctx) await this.handlePermissionAsked(perm, ctx)
    }
    for (const item of [...this.pendingQueue]) {
      if (item.kind === "permission" && item.sessionID === sessionID && !liveIDs.has(item.requestID)) {
        this.removePendingPermission(item.requestID)
      }
    }
  }

  async getChatSession(ctx: any): Promise<string> {
    if (this.activeSessionID && this.isWASession(this.activeSessionID)) {
      try {
        const found = await ctx.session.get({ sessionID: this.activeSessionID })
        const info = found?.data ?? found
        if (info?.id) return this.activeSessionID
      } catch {
        // session is gone; create a new one below
      }
    }
    return await this.createNamedSession(ctx)
  }

  tagsFile(): string {
    return path.join(DATA_DIR, "sessions.json")
  }

  loadTags() {
    try {
      const file = this.tagsFile()
      if (!fs.existsSync(file)) return
      const data = JSON.parse(fs.readFileSync(file, "utf8"))
      if (data && typeof data === "object") {
        if (typeof data.activeSession === "string") this.activeSessionID = data.activeSession
      }
    } catch {
      // ignore
    }
  }

  saveTags() {
    try {
      ensureDirs()
      fs.writeFileSync(
        this.tagsFile(),
        JSON.stringify({ activeSession: this.activeSessionID }, null, 2),
        "utf8",
      )
    } catch {
      // ignore
    }
  }

  async listSessions(ctx: any): Promise<Array<{ id: string; title: string }>> {
    let items: any[] = []
    try {
      if (typeof ctx?.session?.list === "function") {
        const result = await ctx.session.list({ limit: 20, order: "desc" })
        items = Array.isArray(result) ? result : (result?.data ?? [])
      }
    } catch {
      // fall through to CLI
    }
    if (!Array.isArray(items) || items.length === 0) {
      const cli = await this.runCliJson("/api/session?limit=20")
      if (Array.isArray(cli?.data)) items = cli.data
    }
    return (Array.isArray(items) ? items : [])
      .filter((s: any) => s?.id && String(s.id).startsWith("ses"))
      .filter((s: any) => this.isWASession(s.id))
      .map((s: any) => ({ id: String(s.id), title: String(s.title || s.id) }))
  }

  async handleCommand(text: string, ctx: any): Promise<boolean> {
    const raw = text.trim()
    if (!raw.startsWith("$")) return false
    const body = raw.slice(1).trim()
    const parts = body.split(/\s+/)
    const cmd = (parts[0] || "").toLowerCase()

    if (cmd === "help" || cmd === "commands" || !cmd) {
      await this.sendMessage(
        [
          `${BOT_PREFIX}\n*Commands*`,
          "",
          "`$ls` — last 5 sessions",
          "`$1`–`$5` — switch to a listed session",
          "`$clear` — detach current session",
          "`$rename <name>` — rename current session",
          "`$models` — list free models",
          "`$model <n>` — switch model",
          "`$status` — bridge + pending prompts",
          "`$resend` — re-send the current question",
          "`$screenshot` — send desktop screenshot",
          "`$chat <text>` — chat, ignoring any pending question",
        ].join("\n"),
      )
      return true
    }

    if (cmd === "ls" || cmd === "sessions" || cmd === "list") {
      const sessions = (await this.listSessions(ctx)).slice(-5)
      if (sessions.length === 0) {
        await this.sendMessage(`${BOT_PREFIX}\nNo sessions found.`)
        return true
      }
      this.lastList = sessions.map((s) => s.id)
      const lines = ["*Last 5 sessions*", ""]
      sessions.forEach((s, i) => {
        const active = this.activeSessionID === s.id
        lines.push(`*$${i + 1}.*${active ? " (active)" : ""} ${s.title}`)
      })
      lines.push("", "_Send `$<number>` to switch._")
      await this.sendMessage(`${BOT_PREFIX}\n${lines.join("\n")}`)
      return true
    }

    // $1–$5 switch to a session from the last $ls listing.
    if (/^[1-5]$/.test(cmd)) {
      const n = Number(cmd)
      if (n < 1 || n > this.lastList.length) {
        await this.sendMessage(`${BOT_PREFIX}\nSend \`$ls\` first to list sessions.`)
        return true
      }
      const id = this.lastList[n - 1]
      this.activeSessionID = id
      this.saveTags()
      const title = (await this.listSessions(ctx)).find((s) => s.id === id)?.title || id
      await this.sendMessage(`Switched to *${title}*`)
      return true
    }

    if (cmd === "clear") {
      this.activeSessionID = undefined
      this.saveTags()
      await this.sendMessage(`Detached. Your next message starts a new session.`)
      return true
    }

    if (cmd === "rename") {
      if (!this.activeSessionID) {
        await this.sendMessage(`${BOT_PREFIX}\nNo active session to rename.`)
        return true
      }
      const name = parts.slice(1).join(" ").trim()
      if (!name) {
        await this.sendMessage(`${BOT_PREFIX}\nUsage: \`$rename <name>\``)
        return true
      }
      try {
        await ctx.session.update({ sessionID: this.activeSessionID, title: name })
        const folder = this.sessionFolders.get(this.activeSessionID)
        if (folder) {
          const renamed = path.join(SESSIONS_DIR, name.replace(/[^a-zA-Z0-9_-]/g, "-"))
          if (renamed !== folder && !fs.existsSync(renamed)) {
            fs.renameSync(folder, renamed)
            this.sessionFolders.set(this.activeSessionID, renamed)
            this.saveSessionFolders()
          }
        }
        await this.sendMessage(`Renamed to *${name}*`)
      } catch (err: any) {
        await this.sendMessage(`Rename failed: ${String(err?.message || err).slice(0, 200)}`)
      }
      return true
    }

    if (cmd === "status") {
      await this.sendMessage(
        [
          `${BOT_PREFIX}\n*Bridge is active.*`,
          `Pending prompts: *${this.pendingQueue.length}*`,
          this.activeSessionID ? `Active: *${this.folderNameFor(this.activeSessionID) || this.activeSessionID}*` : "Active: none",
        ].join("\n"),
      )
      return true
    }

    if (cmd === "models") {
      if (this.freeModels.length === 0) await this.loadFreeModels(ctx)
      if (this.freeModels.length === 0) {
        await this.sendMessage(`No free models found.`)
        return true
      }
      const lines = ["*Free models*", ""]
      this.freeModels.forEach((m, i) => lines.push(`*${i + 1}.* ${m.name}  \`${m.id}\``))
      lines.push("", "_Send `$model <number>` to switch._")
      await this.sendMessage(lines.join("\n"))
      return true
    }

    if (cmd === "model") {
      const value = parts.slice(1).join(" ").trim()
      if (!value) {
        await this.sendMessage(`Usage: \`$model <number|name>\` — send \`$models\` for the list.`)
        return true
      }
      if (!this.activeSessionID) {
        await this.sendMessage(`No active session. Send a message first.`)
        return true
      }
      const picked = this.resolveFreeModel(value)
      if (!picked) {
        await this.sendMessage(`Unknown free model. Send \`$models\` for the list.`)
        return true
      }
      try {
        await ctx.session.switchModel({
          sessionID: this.activeSessionID,
          model: { id: picked.id, providerID: picked.providerID, variant: picked.variant },
        })
        await this.sendMessage(`Model set to *${picked.name}*`)
      } catch (err: any) {
        await this.sendMessage(`Could not switch model: ${String(err?.message || err).slice(0, 200)}`)
      }
      return true
    }

    if (cmd === "resend") {
      await this.resendPending()
      return true
    }

    if (cmd === "screenshot") {
      await this.sendMessage(`Capturing screen…`)
      const file = await this.captureScreen()
      if (!file) await this.sendMessage(`Could not capture the screen.`)
      else if (!(await this.sendFile(file, "Desktop screenshot"))) await this.sendMessage(`Could not send the image.`)
      return true
    }

    if (cmd === "new") {
      try {
        const id = await this.createNamedSession(ctx)
        await this.sendMessage(`Created session *${this.folderNameFor(id)}*\nActive now — just send your instruction.`)
      } catch (err: any) {
        await this.sendMessage(`Could not create a session: ${String(err?.message || err).slice(0, 200)}`)
      }
      return true
    }

    if (cmd === "chat") {
      // Chat is handled in routeText/handleIncomingMessage; fall through here.
      return false
    }

    await this.sendMessage(`${BOT_PREFIX}\nUnknown command. Send \`$help\` for the list.`)
    return true
  }

  // Find the context bound to a session's location, when possible.
  async ctxForSession(ctx: any, sessionID: string): Promise<any> {
    try {
      const found = await ctx.session.get({ sessionID })
      const info = found?.data ?? found
      const dir = info?.location?.directory
      if (dir && this.contexts.has(dir)) return this.contexts.get(dir)
    } catch {
      // fall back
    }
    return ctx
  }

  async routeText(text: string, ctx: any): Promise<void> {
    if (this.isStale()) return

    if (await this.handleCommand(text, ctx)) return

    const trimmed = text.trim()
    const targetID = this.activeSessionID || (await this.getChatSession(ctx))
    const targetCtx = await this.ctxForSession(ctx, targetID)
    const label = this.folderNameFor(targetID)
    await this.handleChatMessage(trimmed, targetCtx, undefined, { sessionID: targetID, label })
  }

  cliBinary(): string {
    const cliExe = path.join(
      os.homedir(),
      "AppData",
      "Local",
      "Programs",
      "ai.opencode.desktop",
      "resources",
      "opencode-cli.exe",
    )
    return fs.existsSync(cliExe) ? cliExe : "opencode"
  }

  runCliJson(apiPath: string): Promise<any | undefined> {
    return new Promise((resolve) => {
      try {
        const child = spawn(this.cliBinary(), ["api", "get", apiPath], {
          stdio: ["ignore", "pipe", "ignore"],
          windowsHide: true,
        })
        let out = ""
        child.stdout?.on("data", (d: any) => {
          out += String(d)
        })
        child.on("error", () => resolve(undefined))
        child.on("close", () => {
          try {
            resolve(JSON.parse(out.replace(/^\uFEFF/, "").trim()))
          } catch {
            resolve(undefined)
          }
        })
      } catch {
        resolve(undefined)
      }
    })
  }

  async readSessionMessages(ctx: any, sessionID: string, logShape = false): Promise<any[]> {
    try {
      const result = await ctx.session.context({ sessionID })
      const list = Array.isArray(result)
        ? result
        : Array.isArray(result?.data)
          ? result.data
          : Array.isArray(result?.data?.messages)
            ? result.data.messages
            : Array.isArray(result?.messages)
              ? result.messages
              : []
      if (logShape) {
        const shape = Array.isArray(result)
          ? "array"
          : `${typeof result} keys=${Object.keys(result ?? {}).join("|")} data=${
              Array.isArray(result?.data) ? "array" : typeof result?.data
            }`
        logLine(`session.context shape: ${shape} (parsed ${list.length})`)
      }
      if (list.length > 0) return list
    } catch (err: any) {
      if (logShape) logLine(`session.context failed: ${err?.message || err}`)
    }

    // Fallback: ask the running server directly through the CLI.
    const cli = await this.runCliJson(`/api/session/${sessionID}/context`)
    if (Array.isArray(cli?.data)) return cli.data
    if (Array.isArray(cli)) return cli
    return []
  }

  extractAssistantText(messages: any[]): string {    for (let i = messages.length - 1; i >= 0; i--) {
      const message = messages[i]
      const type = message?.type ?? message?.info?.role
      if (type !== "assistant") continue
      const content = message?.content ?? message?.parts ?? []
      if (!Array.isArray(content)) continue
      const text = content
        .filter((part: any) => (part?.type === "text" || part?.type === "markdown") && typeof part.text === "string")
        .map((part: any) => part.text)
        .join("\n\n")
        .trim()
      if (text) return text
    }
    return ""
  }

  async chatReply(
    text: string,
    ctx: any,
    files?: Array<{ uri: string; name?: string; mime?: string; source?: any }>,
    opts?: { sessionID?: string; label?: string },
  ): Promise<void> {
    const sessionID = opts?.sessionID ?? (await this.getChatSession(ctx))
    this.chatActive.set(sessionID, Date.now() + 15 * 60 * 1000)

    const promptText = text && text.trim() ? text : files?.length ? "[Sent media from WhatsApp]" : ""
    if (typeof ctx?.session?.prompt !== "function" && !(files && files.length)) {
      await this.sendMessage(`${BOT_PREFIX}\nCould not accept chat prompts from this OpenCode plugin context.`)
      return
    }

    const startedAt = Date.now()
    await this.sendMessage(`${BOT_PREFIX}\nWorking on it...`)
    try {
      if (files?.length && typeof ctx?.session?.prompt === "function") {
        try {
          await ctx.session.prompt({ sessionID, text: promptText, files })
        } catch (err: any) {
          logLine(`ctx.session.prompt with files failed, trying CLI API: ${err?.message || err}`)
          const ok = await this.callCliApi("post", `/api/session/${sessionID}/prompt`, {
            text: promptText,
            files,
          })
          if (!ok) throw err
        }
      } else if (files?.length) {
        const ok = await this.callCliApi("post", `/api/session/${sessionID}/prompt`, {
          text: promptText,
          files,
        })
        if (!ok) throw new Error("CLI prompt API failed")
      } else if (typeof ctx?.session?.prompt === "function") {
        await ctx.session.prompt({ sessionID, text: promptText })
      } else {
        const ok = await this.callCliApi("post", `/api/session/${sessionID}/prompt`, { text: promptText })
        if (!ok) throw new Error("No prompt method available")
      }
    } catch (err: any) {
      logLine(`chatReply prompt failed: ${err?.message || err}`)
      await this.sendMessage(`${BOT_PREFIX}\nCould not send that message to OpenCode: ${String(err?.message || err).slice(0, 300)}`)
      return
    }

    let reply = ""
    let failed = false
    let shapeLogged = false
    const deadline = Date.now() + 240_000
    while (Date.now() < deadline) {
      await new Promise((r) => setTimeout(r, 2000))
      try {
        const found = await ctx.session.get({ sessionID })
        const info = found?.data ?? found
        if (info?.outcome === "failed") {
          const updated = Number(info?.time?.updated ?? info?.time?.busy ?? 0)
          // Ignore a failure left over from an earlier turn.
          if (updated >= startedAt - 2000) {
            failed = true
            break
          }
        }
      } catch {
        // ignore; keep polling messages
      }
      const list = await this.readSessionMessages(ctx, sessionID, !shapeLogged)
      if (!shapeLogged) {
        shapeLogged = true
        logLine(`context messages parsed: ${list.length}`)
      }
      const last = list[list.length - 1]
      const assistantIndex = (() => {
        for (let i = list.length - 1; i >= 0; i--) {
          const type = list[i]?.type ?? list[i]?.info?.role
          if (type === "assistant") return i
        }
        return -1
      })()
      if (assistantIndex >= 0) {
        const message = list[assistantIndex]
        const created = message?.time?.created ?? message?.info?.time?.created ?? 0
        const completed = Boolean(message?.time?.completed ?? message?.info?.time?.completed)
        const idleAfter = list.slice(assistantIndex + 1).some((m: any) => (m?.type ?? m?.info?.role) === "idle")
        if (created >= startedAt - 2000 && (completed || idleAfter)) {
          const text = this.extractAssistantText([message])
          if (text) {
            reply = text
            break
          }
          // Reasoning-only or empty assistant output is not an answer; keep waiting.
        }
      }
    }

    if (failed) {
      await this.sendMessage(`The model failed to respond. Send \`$models\` to pick another one.`)
      return
    }
    if (!reply) {
      await this.sendMessage(`No reply from the model — send \`$models\` to switch.`)
      return
    }
    logLine(`Reply preview: ${reply.slice(0, 120).replace(/\s+/g, " ")}`)
    const footer = await this.buildFooter(ctx, sessionID)
    await this.sendChunked(reply, footer)
  }

  async buildFooter(ctx: any, sessionID?: string): Promise<string> {
    try {
      if (!sessionID) return ""
      const found = await ctx.session.get({ sessionID })
      const info = found?.data ?? found
      let model: any
      let ref = info?.model
      if (ref && typeof ctx.model?.list === "function") {
        const list = await ctx.model.list()
        const items = Array.isArray(list) ? list : (list?.data ?? [])
        model = items.find((m: any) => m?.id === ref.id && m?.providerID === ref.providerID)
      }
      if (!model && typeof ctx.model?.default === "function") {
        const d = await ctx.model.default()
        model = d?.data ?? d
        ref = ref || model
      }
      const name = model?.name || ref?.id || model?.id || "model"
      const limit = Number(model?.limit?.context || 0)
      const messages = await this.readSessionMessages(ctx, sessionID)
      let last: any
      for (let i = messages.length - 1; i >= 0; i--) {
        const role = messages[i]?.info?.role ?? messages[i]?.type
        if (role === "assistant") {
          last = messages[i]
          break
        }
      }
      const t = last?.info?.tokens ?? last?.tokens ?? {}
      const used = Number(t.input || 0) + Number(t.cache?.read || 0) + Number(t.cache?.write || 0)
      const fmt = (n: number) => (n >= 1_000_000 ? `${(n / 1_000_000).toFixed(1)}m` : n >= 1000 ? `${(n / 1000).toFixed(0)}k` : `${n}`)
      const ctxText = limit > 0 ? `${Math.round((used / limit) * 100)}% (${fmt(used)}/${fmt(limit)})` : fmt(used)
      return `_${name} · ctx ${ctxText}_`
    } catch {
      return ""
    }
  }

  async loadFreeModels(ctx: any): Promise<void> {
    try {
      const list = typeof ctx.model?.list === "function" ? await ctx.model.list() : []
      const items = Array.isArray(list) ? list : (list?.data ?? [])
      this.freeModels = items
        .filter((m: any) => {
          const c = Array.isArray(m?.cost) ? m.cost[0] : m?.cost
          const cache = c?.cache ?? {}
          return c && c.input === 0 && c.output === 0 && cache.read === 0 && cache.write === 0
        })
        // Tested 2026-11-30: these free models fail upstream ("Model is unavailable").
        .filter((m: any) => !["seaglass-alpha-free", "tidepool-alpha-free"].includes(m?.id))
        .map((m: any) => ({ id: m.id, providerID: m.providerID, name: m.name || m.id, variant: m.variant }))
      logLine(`Free models loaded: ${this.freeModels.length}`)
    } catch (err: any) {
      logLine(`loadFreeModels failed: ${err?.message || err}`)
    }
  }

  resolveFreeModel(value: string) {
    const clean = value.trim().toLowerCase()
    const byIndex = /^\d+$/.test(clean) ? this.freeModels[Number(clean) - 1] : undefined
    return byIndex || this.freeModels.find((m) => m.id.toLowerCase() === clean || m.name.toLowerCase() === clean)
  }

  async sendChunked(text: string, footer = "") {
    const limit = 3500 - footer.length - 2
    if (text.length <= limit) {
      await this.sendMessage(footer ? `${text}\n\n${footer}` : text)
      return
    }
    for (let i = 0; i < text.length; i += limit) {
      const chunk = text.slice(i, i + limit)
      const last = i + limit >= text.length
      await this.sendMessage(last && footer ? `${chunk}\n\n${footer}` : chunk)
      await new Promise((r) => setTimeout(r, 350))
    }
  }

  // Route a free-text WhatsApp message to the OpenCode agent and send the answer back.

  handleChatMessage(
    text: string,
    ctx: any,
    files?: Array<{ uri: string; name?: string; mime?: string; source?: any }>,
    opts?: { sessionID?: string; label?: string },
  ) {
    this.chatChain = this.chatChain
      .then(() => this.chatReply(text, ctx, files, opts))
      .catch((err: any) => {
        logLine(`chatReply error: ${String(err?.message || err)}`)
      })
    return this.chatChain
  }

  async handleIncomingText(text: string) {
    if (this.isStale()) return
    const ctx =
      this.resolveCtx(this.sessionFolders.get(this.activeSessionID || "")) ||
      this.resolveCtx(this.contexts.values().next().value) ||
      this.contexts.values().next().value
    if (!ctx) {
      await this.sendMessage(`No OpenCode location is loaded yet. Try again in a moment.`)
      return
    }
    await this.routeText(text, ctx)
  }

  startPruneLoop() {
    if (this.pruneTimer) return
    this.pruneTimer = setInterval(() => {
      if (this.isStale()) {
        if (this.pruneTimer) clearInterval(this.pruneTimer)
        this.pruneTimer = undefined
        return
      }
      void this.pruneStale()
    }, 60_000)
  }

  isStale(): boolean {
    return (globalThis as any).__opencodeWhatsAppGeneration !== this.generation
  }

  stop() {
    try {
      if (this.reconnectTimer) clearTimeout(this.reconnectTimer)
      this.reconnectTimer = undefined
      if (this.pruneTimer) clearInterval(this.pruneTimer)
      this.pruneTimer = undefined
      if (this.inboxTimer) clearInterval(this.inboxTimer)
      this.inboxTimer = undefined
      if (this.promptPollTimer) clearInterval(this.promptPollTimer)
      this.promptPollTimer = undefined
      if (this.sock?.ev?.removeAllListeners) this.sock.ev.removeAllListeners()
      if (this.sock?.end) this.sock.end(undefined)
      logLine("Bridge stopped (replaced by newer plugin version)")
    } catch (err: any) {
      logLine(`Bridge stop error: ${err?.message || err}`)
    }
    this.sock = null
    this.connected = false
    this.connecting = false
  }

  constructor() {
    ensureDirs()
    this.loadWASessions()
    this.loadSessionFolders()
    this.restorePending()
  }

  loadWASessions() {
    try {
      const data = JSON.parse(fs.readFileSync(WA_SESSIONS_PATH, "utf8"))
      if (Array.isArray(data)) {
        for (const id of data) {
          if (typeof id === "string" && id.startsWith("ses")) this.waSessionIDs.add(id)
        }
      }
    } catch {
      // no registry yet
    }
  }

  saveWASessions() {
    try {
      ensureDirs()
      fs.writeFileSync(WA_SESSIONS_PATH, JSON.stringify([...this.waSessionIDs], null, 2), "utf8")
    } catch {
      // ignore
    }
  }

  registerWASession(id?: string | null) {
    if (typeof id !== "string" || !id.startsWith("ses")) return
    if (this.waSessionIDs.has(id)) return
    this.waSessionIDs.add(id)
    this.saveWASessions()
    logLine(`Registered WhatsApp session ${id}`)
  }

  isWASession(id?: string | null): boolean {
    return typeof id === "string" && this.waSessionIDs.has(id)
  }

  loadSessionFolders() {
    try {
      const data = JSON.parse(fs.readFileSync(SESSION_FOLDERS_PATH, "utf8"))
      if (data && typeof data === "object") {
        for (const [id, folder] of Object.entries(data)) {
          if (typeof id === "string" && typeof folder === "string") this.sessionFolders.set(id, folder)
        }
      }
    } catch {
      // no folder map yet
    }
  }

  saveSessionFolders() {
    try {
      ensureDirs()
      const out: Record<string, string> = {}
      for (const [id, folder] of this.sessionFolders) out[id] = folder
      fs.writeFileSync(SESSION_FOLDERS_PATH, JSON.stringify(out, null, 2), "utf8")
    } catch {
      // ignore
    }
  }

  folderNameFor(sessionID?: string | null): string | undefined {
    if (!sessionID) return undefined
    const folder = this.sessionFolders.get(sessionID)
    return folder ? path.basename(folder) : undefined
  }

  createSessionWorkspace(name: string): string {
    ensureDirs()
    const dir = path.join(SESSIONS_DIR, name)
    fs.mkdirSync(dir, { recursive: false })
    let template = ""
    try {
      template = fs.readFileSync(AGENTS_TEMPLATE_PATH, "utf8")
    } catch {
      logLine("No AGENTS.md template found; using empty instructions")
    }
    fs.writeFileSync(path.join(dir, "AGENTS.md"), template.endsWith("\n") ? template : `${template}\n`, "utf8")
    return dir
  }

  async createNamedSession(ctx: any): Promise<string> {
    const taken = new Set<string>()
    for (const folder of this.sessionFolders.values()) taken.add(path.basename(folder))
    const name = generateSessionName(taken)
    const dir = this.createSessionWorkspace(name)
    try {
      const created = await ctx.session.create({
        title: name,
        location: { directory: dir },
        model: { id: "hy4-flash-free", providerID: "opencode", variant: "default" },
      })
      const info = created?.data ?? created
      const id = info?.id
      if (!id) throw new Error("session id missing")
      this.registerWASession(id)
      this.sessionFolders.set(id, dir)
      this.saveSessionFolders()
      this.activeSessionID = id
      this.saveTags()
      logLine(`Created WhatsApp session ${name} (${id}) in ${dir}`)
      return id
    } catch (err: any) {
      logLine(`createNamedSession failed: ${err?.message || err}`)
      throw err
    }
  }

  resolveCtx(dir?: string): any {
    if (dir && this.contexts.has(dir)) return this.contexts.get(dir)
    const first = this.contexts.values().next().value
    return first
  }

  persistPending() {
    try {
      ensureDirs()
      const plain = this.pendingQueue.map((item) => {
        const { ctx, ...rest } = item as any
        return rest
      })
      fs.writeFileSync(path.join(DATA_DIR, "pending.json"), JSON.stringify(plain, null, 2), "utf8")
    } catch {
      // ignore
    }
  }

  // Drop queued prompts whose form/permission no longer exists on the server
  // (answered or cancelled while the plugin was not listening).
  async pruneStale(): Promise<number> {
    const before = this.pendingQueue.length
    const keep: PendingItem[] = []

    for (const item of this.pendingQueue) {
      if (item.kind === "permission") {
        keep.push(item)
        continue
      }
      let forms: any[] | undefined
      const ctx = (item as PendingForm).ctx || this.resolveCtx((item as PendingForm).dir)
      try {
        if (typeof ctx?.session?.form?.list === "function") {
          const result = await ctx.session.form.list({ sessionID: item.sessionID })
          const list = Array.isArray(result) ? result : (result?.data ?? undefined)
          if (Array.isArray(list)) forms = list
        }
      } catch {
        // try the CLI below
      }
      if (!forms) {
        const cli = await this.runCliJson(`/api/session/${item.sessionID}/form`)
        if (Array.isArray(cli?.data)) forms = cli.data
        else if (Array.isArray(cli)) forms = cli
      }
      if (forms) {
        if (forms.some((f: any) => f?.id === item.formID)) keep.push(item)
        continue
      }
      keep.push(item)
    }

    this.pendingQueue = keep
    if (keep.length !== before) this.persistPending()
    return before - keep.length
  }

  restorePending() {
    try {
      const file = path.join(DATA_DIR, "pending.json")
      if (!fs.existsSync(file)) return
      const raw = JSON.parse(fs.readFileSync(file, "utf8"))
      if (!Array.isArray(raw)) return
      const restored: PendingItem[] = []
      for (const item of raw) {
        if (!item || typeof item !== "object") continue
        // Only restore items younger than 12 hours
        if (typeof item.createdAt === "number" && Date.now() - item.createdAt > 12 * 60 * 60 * 1000) continue
        if (item.kind === "form" && item.formID) {
          restored.push({ ...item, ctx: undefined } as PendingForm)
        } else if (item.kind === "permission" && item.requestID) {
          restored.push({ ...item, ctx: undefined } as PendingPermission)
        }
      }
      if (restored.length > 0) {
        this.pendingQueue = restored
        logLine(`Restored ${restored.length} pending item(s) from disk`)
      }
    } catch (err: any) {
      logLine(`restorePending error: ${err?.message || err}`)
    }
  }

  getTargetJid(): string | undefined {
    if (this.targetJidOverride) return this.targetJidOverride
    try {
      const digits = fs.readFileSync(TARGET_PATH, "utf8").replace(/\D/g, "")
      if (digits) return `${digits}@s.whatsapp.net`
    } catch {
      // no target file configured
    }
    return this.selfPhoneJid || this.selfLidJid
  }

  isSelfOrTargetChat(msg: any): boolean {
    const remoteJid = normalizeJid(msg?.key?.remoteJid)
    const remoteJidAlt = normalizeJid(msg?.key?.remoteJidAlt)
    const candidates = [remoteJid, remoteJidAlt].filter(Boolean) as string[]
    const allowed = [this.getTargetJid(), this.selfPhoneJid, this.selfLidJid].filter(Boolean) as string[]
    try {
      const extra = fs
        .readFileSync(ALLOWED_JIDS_PATH, "utf8")
        .split(/\r?\n/)
        .map((line) => normalizeJid(line.trim()))
        .filter(Boolean) as string[]
      allowed.push(...extra)
    } catch {
      // no extra allowed JIDs
    }
    return candidates.some((c) => allowed.includes(c))
  }

  async start() {
    if (this.isStale()) return
    if (this.connecting || this.connected) return
    this.connecting = true
    logLine("Starting WhatsApp Baileys connection...")
    writeStatus({ state: "connecting" })

    try {
      const { state, saveCreds } = await useMultiFileAuthState(AUTH_DIR)
      let version: [number, number, number] | undefined
      try {
        const latest = await fetchLatestBaileysVersion()
        version = latest.version
      } catch {
        // fall back to bundled version
      }

      const sock = makeWASocket({
        ...(version ? { version } : {}),
        auth: state,
        logger: pino({ level: "silent" }) as any,
        browser: Browsers.ubuntu("Chrome"),
        printQRInTerminal: false,
        markOnlineOnConnect: false,
        syncFullHistory: false,
      })

      this.sock = sock

      sock.ev.on("creds.update", saveCreds)

      let pairingRequested = false
      sock.ev.on("connection.update", async (update: any) => {
        if (this.isStale()) return
        // Ignore events from a socket we have already replaced; otherwise a
        // late "close" from the old socket resets state and reconnects in a loop.
        if (this.sock !== sock) return
        const { connection, lastDisconnect, qr } = update

        const pairingPhone = (process.env.OPENCODE_WHATSAPP_PAIRING_PHONE || "").replace(/[^0-9]/g, "")
        if (qr && pairingPhone && !state.creds.registered && !pairingRequested) {
          pairingRequested = true
          try {
            const code = await sock.requestPairingCode(pairingPhone)
            logLine(`Pairing code for ${pairingPhone}: ${code}`)
            fs.writeFileSync(path.join(DATA_DIR, "pairing_code.txt"), code, "utf8")
            writeStatus({ state: "pairing_code", pairingCode: code, pairingPhone })
          } catch (err: any) {
            logLine(`Failed to request pairing code: ${err?.message || err}`)
          }
        }

        if (qr) {
          logLine("QR code received; generating qr.png and qr.html")
          try {
            await QRCode.toFile(QR_PNG_PATH, qr, {
              type: "png",
              width: 420,
              margin: 2,
            })
            const dataUrl = await QRCode.toDataURL(qr, { width: 420, margin: 2 })
            const html = `<!doctype html>
<html>
<head>
  <meta charset="utf-8" />
  <meta http-equiv="refresh" content="5" />
  <title>Connect WhatsApp to OpenCode</title>
  <style>
    body { font-family: system-ui, -apple-system, sans-serif; background: #0f172a; color: #f8fafc; display: flex; align-items: center; justify-content: center; min-height: 100vh; margin: 0; }
    .card { background: #1e293b; border: 1px solid #334155; border-radius: 16px; padding: 32px; text-align: center; max-width: 420px; box-shadow: 0 20px 40px rgba(0,0,0,0.4); }
    h1 { font-size: 22px; margin: 0 0 8px; }
    p { color: #94a3b8; font-size: 14px; line-height: 1.5; margin: 0 0 20px; }
    img { border-radius: 12px; background: white; padding: 12px; width: 280px; height: 280px; }
    .steps { text-align: left; margin-top: 20px; font-size: 13px; color: #cbd5e1; background: #0f172a; padding: 14px 18px; border-radius: 10px; }
    .steps li { margin: 6px 0; }
  </style>
</head>
<body>
  <div class="card">
    <h1>Connect WhatsApp to OpenCode</h1>
    <p>Scan this QR code with WhatsApp on your phone to receive and answer OpenCode questions.</p>
    <img src="${dataUrl}" alt="WhatsApp QR Code" />
    <ol class="steps">
      <li>Open <b>WhatsApp</b> on your phone</li>
      <li>Tap <b>Menu (⋮)</b> or <b>Settings</b> &rarr; <b>Linked Devices</b></li>
      <li>Tap <b>Link a Device</b> and scan this code</li>
    </ol>
  </div>
</body>
</html>`
            fs.writeFileSync(QR_HTML_PATH, html, "utf8")
            writeStatus({
              state: "qr_ready",
              qrPngPath: QR_PNG_PATH,
              qrHtmlPath: QR_HTML_PATH,
            })
          } catch (err: any) {
            logLine(`QR generation error: ${err?.message || err}`)
          }
        }

        if (connection === "open") {
          // A reconnect scheduled by an earlier close is no longer needed.
          if (this.reconnectTimer) {
            clearTimeout(this.reconnectTimer)
            this.reconnectTimer = undefined
          }
          this.connecting = false
          this.connected = true
          this.selfPhoneJid = normalizeJid(sock.user?.id)
          this.selfLidJid = normalizeJid(sock.user?.lid)
          logLine(`WhatsApp connected! user=${this.selfPhoneJid} lid=${this.selfLidJid}`)
          writeStatus({
            state: "connected",
            selfPhoneJid: this.selfPhoneJid,
            selfLidJid: this.selfLidJid,
            targetJid: this.getTargetJid(),
          })

          // Update QR HTML page to show connected status
          try {
            fs.writeFileSync(
              QR_HTML_PATH,
              `<!doctype html><html><head><meta charset="utf-8"/><title>WhatsApp Connected</title><style>body{font-family:system-ui,sans-serif;background:#0f172a;color:#f8fafc;display:flex;align-items:center;justify-content:center;min-height:100vh;margin:0}.card{background:#1e293b;border:1px solid #22c55e;border-radius:16px;padding:32px;text-align:center;max-width:420px}h1{color:#4ade80;margin:0 0 12px}p{color:#cbd5e1;font-size:15px;line-height:1.5}</style></head><body><div class="card"><h1>✅ WhatsApp Connected!</h1><p>OpenCode is now linked to <b>${this.selfPhoneJid || "your WhatsApp"}</b>.<br/><br/>Whenever OpenCode has a question or needs permission, it will message you on WhatsApp.</p></div></body></html>`,
              "utf8",
            )
            const welcomedFlag = path.join(DATA_DIR, "welcomed.flag")
            if (!fs.existsSync(welcomedFlag)) {
              fs.writeFileSync(welcomedFlag, new Date().toISOString(), "utf8")
              setTimeout(() => {
                void this.sendMessage(
                  `Connected. Questions and permissions will arrive here.\n\nReply with the option number or type your own answer.`,
                )
              }, 1500)
            }
          } catch {
            // ignore
          }
        }

        if (connection === "close") {
          this.connecting = false
          this.connected = false
          const statusCode = (lastDisconnect?.error as any)?.output?.statusCode
          const shouldReconnect = statusCode !== DisconnectReason.loggedOut
          logLine(`WhatsApp connection closed (status=${statusCode}, reconnect=${shouldReconnect})`)
          writeStatus({ state: "disconnected", statusCode, shouldReconnect })

          if (shouldReconnect) {
            if (this.reconnectTimer) clearTimeout(this.reconnectTimer)
            this.reconnectTimer = setTimeout(() => {
              void this.start()
            }, 4000)
          } else {
            // Logged out: clear auth dir so a fresh QR code can be generated
            try {
              fs.rmSync(AUTH_DIR, { recursive: true, force: true })
              ensureDirs()
            } catch {
              // ignore
            }
            this.reconnectTimer = setTimeout(() => {
              void this.start()
            }, 2000)
          }
        }
      })

      sock.ev.on("messages.upsert", async (m: any) => {
        if (this.isStale()) return
        const incoming = m.messages || []
        logLine(
          `UPSERT type=${m.type} count=${incoming.length} ` +
            incoming
              .slice(0, 3)
              .map((x: any) => `${x?.key?.remoteJid}|${x?.key?.remoteJidAlt}|${x?.key?.id}`)
              .join(";"),
        )
        // Baileys sometimes replays messages as "append" after a reconnect.
        // Accept both types, but dedupe by message ID so replays are harmless.
        if (m.type !== "notify" && m.type !== "append") return
        for (const msg of incoming) {
          const id = msg?.key?.id
          if (id && this.receivedMessageIDs.has(id)) continue
          if (id) {
            this.receivedMessageIDs.add(id)
            if (this.receivedMessageIDs.size > 500) {
              const first = this.receivedMessageIDs.values().next().value
              if (first) this.receivedMessageIDs.delete(first)
            }
          }
          await this.handleIncomingMessage(msg)
        }
      })
    } catch (err: any) {
      this.connecting = false
      logLine(`WhatsApp start error: ${err?.message || err}`)
      writeStatus({ state: "error", error: String(err?.message || err) })
      this.reconnectTimer = setTimeout(() => {
        void this.start()
      }, 6000)
    }
  }

  async sendMessage(text: string): Promise<boolean> {
    const jid = this.getTargetJid()
    if (!jid) {
      logLine("Cannot send WhatsApp message: no target JID")
      return false
    }
    const fullText = text.replace(/^\n+/, "")

    for (let attempt = 1; attempt <= 5; attempt++) {
      if (!this.connected || !this.sock) {
        await this.forceReconnect()
        await new Promise((r) => setTimeout(r, 3500))
      }
      try {
        const sent = await this.sock.sendMessage(jid, { text: fullText })
        if (sent?.key?.id) {
          this.sentMessageIds.add(sent.key.id)
          if (this.sentMessageIds.size > 500) {
            const first = this.sentMessageIds.values().next().value
            if (first) this.sentMessageIds.delete(first)
          }
        }
        logLine(`Sent WhatsApp message to ${jid} (id=${sent?.key?.id}): ${fullText.slice(0, 200).replace(/\n/g, " | ")}`)
        return true
      } catch (err: any) {
        logLine(`Send attempt ${attempt} failed: ${err?.message || err}`)
        await this.forceReconnect()
        await new Promise((r) => setTimeout(r, 3000 * attempt))
      }
    }
    logLine("Giving up sending WhatsApp message")
    return false
  }

  async forceReconnect() {
    try {
      if (this.sock?.ev?.removeAllListeners) this.sock.ev.removeAllListeners()
      if (this.sock?.end) this.sock.end(undefined)
    } catch {
      // ignore
    }
    this.sock = null
    this.connected = false
    this.connecting = false
    await this.start()
  }

  mimeFor(file: string): string {
    const ext = path.extname(file).toLowerCase()
    switch (ext) {
      case ".png":
        return "image/png"
      case ".jpg":
      case ".jpeg":
        return "image/jpeg"
      case ".webp":
        return "image/webp"
      case ".gif":
        return "image/gif"
      case ".pdf":
        return "application/pdf"
      case ".mp4":
        return "video/mp4"
      default:
        return "application/octet-stream"
    }
  }

  // Send a local file (screenshot, chart, PDF...) to the user's WhatsApp.
  async sendFile(filePath: string, caption?: string): Promise<boolean> {
    try {
      const resolved = path.isAbsolute(filePath) ? filePath : path.resolve(filePath)
      if (!fs.existsSync(resolved)) {
        logLine(`sendFile: not found ${resolved}`)
        return false
      }
      const stat = fs.statSync(resolved)
      if (stat.size > 60 * 1024 * 1024) {
        logLine(`sendFile: too large ${resolved} (${stat.size} bytes)`)
        return false
      }
      const jid = this.getTargetJid()
      if (!jid) return false

      const mime = this.mimeFor(resolved)
      const buffer = fs.readFileSync(resolved)
      const isImage = mime.startsWith("image/")
      const payload: any = isImage
        ? { image: buffer, mimetype: mime, caption: caption || "" }
        : mime === "video/mp4"
          ? { video: buffer, mimetype: mime, caption: caption || "" }
          : { document: buffer, mimetype: mime, fileName: path.basename(resolved), caption: caption || "" }

      for (let attempt = 1; attempt <= 3; attempt++) {
        if (!this.connected || !this.sock) {
          await this.forceReconnect()
          await new Promise((r) => setTimeout(r, 3500))
        }
        try {
          const sent = await this.sock.sendMessage(jid, payload)
          if (sent?.key?.id) this.sentMessageIds.add(sent.key.id)
          logLine(`Sent ${isImage ? "image" : "file"} to ${jid}: ${path.basename(resolved)}`)
          return true
        } catch (err: any) {
          logLine(`sendFile attempt ${attempt} failed: ${err?.message || err}`)
          await this.forceReconnect()
          await new Promise((r) => setTimeout(r, 2000 * attempt))
        }
      }
      return false
    } catch (err: any) {
      logLine(`sendFile error: ${err?.message || err}`)
      return false
    }
  }

  runCommand(command: string, args: string[]): Promise<boolean> {
    return new Promise((resolve) => {
      try {
        const child = spawn(command, args, { stdio: "ignore", windowsHide: true })
        child.on("error", () => resolve(false))
        child.on("close", (code) => resolve(code === 0))
      } catch {
        resolve(false)
      }
    })
  }

  // Capture the desktop and return the saved image path.
  async captureScreen(): Promise<string | undefined> {
    ensureDirs()
    const file = path.join(MEDIA_DIR, `screenshot-${Date.now()}.png`)
    try {
      if (process.platform === "win32") {
        const escaped = file.replace(/\\/g, "\\\\")
        const script =
          "Add-Type -AssemblyName System.Windows.Forms,System.Drawing; " +
          "$vs=[System.Windows.Forms.SystemInformation]::VirtualScreen; " +
          "$bmp=New-Object System.Drawing.Bitmap $vs.Width,$vs.Height; " +
          "$g=[System.Drawing.Graphics]::FromImage($bmp); " +
          "$g.CopyFromScreen($vs.Left,$vs.Top,0,0,$bmp.Size); " +
          `$bmp.Save('${escaped}',[System.Drawing.Imaging.ImageFormat]::Png); ` +
          "$g.Dispose(); $bmp.Dispose()"
        await this.runCommand("powershell", ["-NoProfile", "-NonInteractive", "-Command", script])
      } else if (process.platform === "darwin") {
        await this.runCommand("screencapture", ["-x", file])
      } else {
        const attempts: Array<[string, string[]]> = [
          ["gnome-screenshot", ["-f", file]],
          ["spectacle", ["-b", "-n", "-o", file]],
          ["scrot", ["-o", file]],
          ["import", ["-window", "root", file]],
        ]
        for (const [cmd, args] of attempts) {
          await this.runCommand(cmd, args)
          if (fs.existsSync(file)) break
        }
      }
    } catch (err: any) {
      logLine(`captureScreen error: ${err?.message || err}`)
    }
    return fs.existsSync(file) ? file : undefined
  }

  // "screenshot" style requests are handled directly, without involving an agent.
  async maybeHandleScreenRequest(text: string): Promise<boolean> {
    const clean = text.trim().toLowerCase().replace(/[.!?]+$/, "")
    const wants =
      clean === "screenshot" ||
      clean === "ss" ||
      clean === "screen shot" ||
      clean === "screen capture" ||
      clean === "take a screenshot" ||
      clean === "send a screenshot" ||
      /^(take |send |get |show )?(me )?(a )?(desktop |screen )?(screenshot|screen shot|screen capture)$/.test(clean)
    if (!wants) return false

    await this.sendMessage(`Capturing screen…`)
    const file = await this.captureScreen()
    if (!file) {
      await this.sendMessage(`Could not capture the screen on this machine.`)
      return true
    }
    const ok = await this.sendFile(file, "Desktop screenshot")
    if (!ok) await this.sendMessage(`Captured the screen but could not send the image.`)
    return true
  }

  formatFieldPrompt(field: FormField, index: number, total: number): string {
    const lines: string[] = []
    const prefix = total > 1 ? `*Question ${index + 1} of ${total}:*\n` : ""
    const title = field.title || field.description || field.key
    const desc = field.title && field.description && field.description !== field.title ? `\n_${field.description}_` : ""
    lines.push(`${prefix}*${title}*${desc}`)

    if (field.options && field.options.length > 0) {
      lines.push("")
      field.options.forEach((opt, idx) => {
        const detail = opt.description ? ` — ${opt.description}` : ""
        lines.push(`*${idx + 1}.* ${opt.label}${detail}`)
      })
      if (field.type === "multiselect") {
        lines.push(`\n_Reply with option numbers separated by commas (e.g. 1, 2) or type your own answer._`)
      } else {
        lines.push(`\n_Reply with a number (1-${field.options.length}) or type your own answer._`)
      }
    } else {
      lines.push(`\n_Reply with your answer._`)
    }
    return lines.join("\n")
  }

  async handleFormCreated(form: any, ctx: any) {
    if (!form?.id || this.notifiedIds.has(form.id)) return
    this.notifiedIds.add(form.id)

    const fields: FormField[] = Array.isArray(form.fields) ? form.fields : []
    if (fields.length === 0) return

    const pending: PendingForm = {
      kind: "form",
      formID: form.id,
      sessionID: form.sessionID,
      dir: ctx?.location?.directory || "",
      title: form.title || "Question",
      fields,
      currentFieldIndex: 0,
      answers: {},
      ctx,
      createdAt: Date.now(),
    }

    // Remove any older settled/stale items for the same formID
    this.pendingQueue = this.pendingQueue.filter((p) => !(p.kind === "form" && p.formID === form.id))
    this.pendingQueue.push(pending)
    this.recentSessions.add(form.sessionID)

    // Focus this session so the next WhatsApp reply lands here.
    this.activeSessionID = form.sessionID
    this.saveTags()

    this.persistPending()

    const body = this.formatFieldPrompt(fields[0], 0, fields.length)
    await this.sendMessage(body)
  }

  async handleQuestionToolFallback(sessionID: string, input: any, ctx: any) {
    // Wait briefly to let form.created handle it first if OpenCode emits form.created for this question
    await new Promise((r) => setTimeout(r, 450))
    const alreadyHandledByForm = this.pendingQueue.some(
      (p) => p.kind === "form" && p.sessionID === sessionID && Date.now() - p.createdAt < 5000,
    )
    if (alreadyHandledByForm) return

    const questions = Array.isArray(input?.questions) ? input.questions : []
    if (questions.length === 0) return

    const hash = `${sessionID}:${questions.map((q: any) => q.question).join("|")}`
    if (this.notifiedIds.has(hash)) return
    this.notifiedIds.add(hash)

    const lines: string[] = []
    questions.forEach((q: any, qIdx: number) => {
      const qHeader = q.header ? `[${q.header}] ` : ""
      lines.push(`\n*${questions.length > 1 ? `Q${qIdx + 1}: ` : ""}${qHeader}${q.question}*`)
      if (Array.isArray(q.options)) {
        q.options.forEach((opt: any, oIdx: number) => {
          lines.push(`*${oIdx + 1}.* ${opt.label}${opt.description ? ` — ${opt.description}` : ""}`)
        })
      }
    })
    await this.sendMessage(lines.join("\n"))
  }

  async handlePermissionAsked(data: any, ctx: any) {
    if (!data?.id || this.notifiedIds.has(data.id)) return
    this.notifiedIds.add(data.id)

    const pending: PendingPermission = {
      kind: "permission",
      requestID: data.id,
      sessionID: data.sessionID,
      dir: ctx?.location?.directory || "",
      action: data.action,
      resources: Array.isArray(data.resources) ? data.resources : [],
      ctx,
      createdAt: Date.now(),
    }
    this.pendingQueue.push(pending)
    this.recentSessions.add(data.sessionID)

    // Focus this session so the next WhatsApp reply lands here.
    this.activeSessionID = data.sessionID
    this.saveTags()

    this.persistPending()

    const lines = [
      `*Permission Needed*`,
      "",
      `Action: \`${data.action}\``,
      pending.resources.length ? `Resources: \`${pending.resources.join(", ")}\`` : "",
      "",
      "*1.* Allow once",
      "*2.* Always allow",
      "*3.* Reject",
      "",
      "_Reply with 1, 2, or 3._",
    ].filter(Boolean)

    await this.sendMessage(lines.join("\n"))
  }

  // Notify WhatsApp when a session finishes a task, so the user hears back
  // even when the run was not started from WhatsApp.
  async handleExecutionDone(event: any, ctx: any) {
    // When quiet.txt exists, do not broadcast completed sessions to WhatsApp.
    // Questions and permission prompts are still forwarded.
    if (fs.existsSync(QUIET_PATH)) return
    try {
      const data = event?.data || {}
      const sessionID = data.sessionID || data.id
      if (!sessionID || !String(sessionID).startsWith("ses")) return

      if (event?.id) {
        if (this.doneEvents.has(event.id)) return
        this.doneEvents.add(event.id)
        if (this.doneEvents.size > 400) {
          const first = this.doneEvents.values().next().value
          if (first) this.doneEvents.delete(first)
        }
      }

      if (this.chatActive.has(sessionID)) return
      const last = this.doneNotified.get(sessionID) || 0
      if (Date.now() - last < 60_000) return

      let info: any
      try {
        const result = await ctx.session.get({ sessionID })
        info = result?.data ?? result
      } catch {
        return
      }
      if (!info?.id) return
      if (info.parentID) return
      if (info.title === "WhatsApp chat") return

      const messages = await this.readSessionMessages(ctx, sessionID)
      const lastAssistant = [...messages].reverse().find((m: any) => (m?.type ?? m?.info?.role) === "assistant")
      if (!lastAssistant) return
      const created = lastAssistant?.time?.created ?? lastAssistant?.info?.time?.created ?? 0
      if (Date.now() - created > 10 * 60 * 1000) return

      const summary = this.extractAssistantText(messages)
      if (!summary) return

      this.doneNotified.set(sessionID, Date.now())

      const head = info.title || sessionID
      const status = event.type
      const label =
        status === "session.execution.failed"
          ? "failed"
          : status === "session.execution.interrupted"
            ? "stopped"
            : "finished"
      const errorText =
        status === "session.execution.failed"
          ? `\n_${String(data?.error?.message || data?.error || "unknown error").slice(0, 300)}_`
          : ""
      const trimmed = summary.length > 700 ? `${summary.slice(0, 700)}…` : summary
      logLine(`Done notification: ${sessionID} (${status})`)

      await this.sendMessage(
        [
          `*${head}* ${label}${errorText}`,
          "",
          trimmed,
          "",
          "_Reply to continue in this session._",
        ]
          .filter((line, i) => line !== "" || i === 2)
          .join("\n"),
      )
    } catch (err: any) {
      logLine(`handleExecutionDone error: ${err?.message || err}`)
    }
  }

  removePendingForm(formID: string) {
    this.pendingQueue = this.pendingQueue.filter((p) => !(p.kind === "form" && p.formID === formID))
    this.persistPending()
  }

  removePendingPermission(requestID: string) {
    this.pendingQueue = this.pendingQueue.filter((p) => !(p.kind === "permission" && p.requestID === requestID))
    this.persistPending()
  }

  // Re-send the prompt for the newest pending item, so a lost message can be recovered.
  async resendPending() {
    const active = this.pendingQueue[this.pendingQueue.length - 1]
    if (!active) {
      await this.sendMessage(
        `Nothing is waiting on you right now.`,
      )
      return
    }
    if (active.kind === "permission") {
      await this.sendMessage(
        [
          `${BOT_PREFIX}\n*Permission Needed*`,
          "",
          `Action: \`${active.action}\``,
          active.resources.length ? `Resources: \`${active.resources.join(", ")}\`` : "",
          "",
          "*1.* Allow once",
          "*2.* Always allow",
          "*3.* Reject",
        ]
          .filter(Boolean)
          .join("\n"),
      )
      return
    }
    const index = active.fields[active.currentFieldIndex] ? active.currentFieldIndex : 0
    const field = active.fields[index]
    if (!field) return
    await this.sendMessage(
      `${BOT_PREFIX}\n*${active.title}*\n\n${this.formatFieldPrompt(field, index, active.fields.length)}`,
    )
  }

  async handleIncomingMessage(msg: any) {
    if (this.isStale()) return
    const id = msg?.key?.id
    if (!id || this.sentMessageIds.has(id)) return
    if (!this.isSelfOrTargetChat(msg)) return

    const text = this.extractMessageText(msg)
    const media = await this.extractIncomingMedia(msg)
    if (!text && (!media || media.length === 0)) return
    const preview = text ? `"${text}"` : `[${media.map((m: any) => m.kind).join(", ")}]`
    logLine(`Received WhatsApp message: ${preview} (from=${msg?.key?.remoteJid}, media=${media.length})`)

    const lower = (text || "").toLowerCase().trim()
    if (lower && (!media || media.length === 0)) {
      if (lower === "/wa status" || lower === "/status" || lower === "status") {
        await this.sendMessage(
          [
            `${BOT_PREFIX}\n*Bridge is active.*`,
            `Pending prompts: *${this.pendingQueue.length}*`,
            this.pendingQueue.length
              ? `Waiting on: ${this.pendingQueue.map((p: any) => (p.kind === "form" ? `question (${p.title})` : `permission (${p.action})`)).join(", ")}`
              : "",
            "_Send *resend* to see the current prompt again._",
          ].filter(Boolean).join("\n"),
        )
        return
      }
      if (lower === "resend" || lower === "?" || lower === "again") {
        await this.resendPending()
        return
      }
      if (await this.maybeHandleScreenRequest(text)) return
    }

    const bridgeCtx =
      this.resolveCtx(this.sessionFolders.get(this.activeSessionID || "")) ||
      this.resolveCtx((this.pendingQueue[this.pendingQueue.length - 1] as any)?.dir) ||
      this.contexts.values().next().value

    // Commands require a $ prefix so normal prompts are never mistaken for commands.
    if (text && (!media || media.length === 0) && bridgeCtx) {
      if (await this.handleCommand(text, bridgeCtx)) return
    }

    const wantsChat = lower.startsWith("chat ") || lower.startsWith("ask ") || media.length > 0
    const active = wantsChat ? undefined : this.pendingQueue[this.pendingQueue.length - 1]
    if (!active) {
      const question = lower.startsWith("chat ") || lower.startsWith("ask ") ? text.replace(/^(chat|ask)\s+/i, "") : text
      if (!bridgeCtx) {
        await this.sendMessage(`${BOT_PREFIX}\nNo OpenCode location is loaded yet. Try again in a moment.`)
        return
      }
      if (media.length > 0) {
        const targetID = this.activeSessionID
        const targetCtx = targetID ? await this.ctxForSession(bridgeCtx, targetID) : bridgeCtx
        await this.handleChatMessage(
          question || "[Image/media received from WhatsApp]",
          targetCtx,
          media,
          targetID ? { sessionID: targetID, label: this.folderNameFor(targetID) } : undefined,
        )
        return
      }
      await this.routeText(question, bridgeCtx)
      return
    }

    if (media.length > 0 && !String(text || "").trim()) {
      await this.sendMessage(
        `${BOT_PREFIX}\nI received your media, but there is a pending prompt. Please answer the prompt with text, or send *resend*.`,
      )
      return
    }

    if (active.kind === "permission") {
      const decisionText = String(text || "").trim().toLowerCase()
      let decision: "once" | "always" | "reject" | undefined
      if (["1", "once", "yes", "y", "allow", "ok"].includes(decisionText)) decision = "once"
      else if (["2", "always", "all"].includes(decisionText)) decision = "always"
      else if (["3", "reject", "no", "n", "deny", "cancel"].includes(decisionText)) decision = "reject"

      if (!decision) {
        await this.sendMessage(
          `${BOT_PREFIX}\n_Please reply with *1* (Allow once), *2* (Always allow), or *3* (Reject)._`,
        )
        return
      }

      this.removePendingPermission(active.requestID)
      const ok = await this.submitPermissionReply(active, decision)
      if (ok) {
        await this.sendMessage(`Permission *${decision}* submitted.`)
      } else {
        await this.sendMessage(
          `Could not submit the permission reply — it may have already been answered.`,
        )
      }
      return
    }

    if (active.kind === "form") {
      const currentField = active.fields[active.currentFieldIndex]
      if (!currentField) return

      active.answers[currentField.key] = this.resolveFieldValue(currentField, String(text || ""))
      active.currentFieldIndex += 1
      this.persistPending()

      if (active.currentFieldIndex < active.fields.length) {
        const nextField = active.fields[active.currentFieldIndex]
        const prompt = this.formatFieldPrompt(nextField, active.currentFieldIndex, active.fields.length)
        await this.sendMessage(`${BOT_PREFIX}\n${prompt}`)
      } else {
        this.removePendingForm(active.formID)
        const ok = await this.submitFormReply(active)
        if (ok) {
          await this.sendMessage(`Answer submitted.`)
        } else {
          await this.sendMessage(
            `Could not submit that answer — the question may have already been answered.`,
          )
        }
      }
    }
  }

  unwrapMessage(m: any): any {
    let cur = m
    for (let i = 0; i < 6 && cur; i++) {
      if (cur.ephemeralMessage?.message) {
        cur = cur.ephemeralMessage.message
        continue
      }
      if (cur.viewOnceMessage?.message) {
        cur = cur.viewOnceMessage.message
        continue
      }
      if (cur.viewOnceMessageV2?.message) {
        cur = cur.viewOnceMessageV2.message
        continue
      }
      if (cur.viewOnceMessageV2Extension?.message) {
        cur = cur.viewOnceMessageV2Extension.message
        continue
      }
      if (cur.documentWithCaptionMessage?.message) {
        cur = cur.documentWithCaptionMessage.message
        continue
      }
      if (cur.editedMessage?.message) {
        cur = cur.editedMessage.message
        continue
      }
      break
    }
    return cur || {}
  }

  extractMessageText(msg: any): string {
    const m = this.unwrapMessage(msg?.message)
    if (!m) return ""
    return (
      m.conversation ||
      m.extendedTextMessage?.text ||
      m.imageMessage?.caption ||
      m.videoMessage?.caption ||
      m.documentMessage?.caption ||
      ""
    ).trim()
  }

  getMediaKind(m: any): { kind: "image" | "video" | "audio" | "document" | "sticker"; node: any } | undefined {
    if (m?.imageMessage) return { kind: "image", node: m.imageMessage }
    if (m?.videoMessage) return { kind: "video", node: m.videoMessage }
    if (m?.audioMessage) return { kind: "audio", node: m.audioMessage }
    if (m?.documentMessage) return { kind: "document", node: m.documentMessage }
    if (m?.stickerMessage) return { kind: "sticker", node: m.stickerMessage }
    return undefined
  }

  extForMime(mime?: string, kind?: string): string {
    const m = String(mime || "").toLowerCase()
    if (m.includes("jpeg") || m.includes("jpg")) return ".jpg"
    if (m.includes("png")) return ".png"
    if (m.includes("webp")) return ".webp"
    if (m.includes("gif")) return ".gif"
    if (m.includes("mp4")) return ".mp4"
    if (m.includes("webm")) return ".webm"
    if (m.includes("ogg")) return ".ogg"
    if (m.includes("mpeg") || m.includes("mp3")) return ".mp3"
    if (m.includes("pdf")) return ".pdf"
    if (kind === "image") return ".jpg"
    if (kind === "video") return ".mp4"
    if (kind === "audio") return ".ogg"
    if (kind === "sticker") return ".webp"
    return ".bin"
  }

  async extractIncomingMedia(msg: any): Promise<Array<{ uri: string; name: string; mime: string; kind: string }>> {
    try {
      const raw = msg?.message
      const m = this.unwrapMessage(raw)
      const media = this.getMediaKind(m)
      if (!media || !downloadMediaMessage) return []
      if (!this.sock) {
        logLine("Cannot download WhatsApp media: socket unavailable")
        return []
      }
      ensureDirs()
      const buf = await downloadMediaMessage(
        msg,
        "buffer",
        {},
        {
          logger: pino({ level: "silent" }) as any,
          reuploadRequest: this.sock.updateMediaMessage,
        },
      )
      if (!buf || !(buf as Buffer).length) return []
      const mime = String(media.node?.mimetype || "application/octet-stream")
      const ext = this.extForMime(mime, media.kind)
      const safeId = String(msg?.key?.id || Date.now()).replace(/[^a-zA-Z0-9_-]/g, "")
      const filename = `${Date.now()}-${safeId}-${media.kind}${ext}`
      const filePath = path.join(MEDIA_DIR, filename)
      fs.writeFileSync(filePath, buf as Buffer)
      const uri = pathToFileURL(filePath).href
      const name = media.node?.fileName || filename
      logLine(`Saved WhatsApp ${media.kind} (${mime}, ${(buf as Buffer).length} bytes) to ${filePath}`)
      return [{ uri, name, mime, kind: media.kind }]
    } catch (err: any) {
      logLine(`Failed to download WhatsApp media: ${err?.message || err}`)
      return []
    }
  }

  resolveFieldValue(field: FormField, rawInput: string): unknown {
    const trimmed = rawInput.trim()
    const options = field.options || []

    if (field.type === "multiselect") {
      const parts = trimmed
        .split(/[,;\n]+/)
        .map((s) => s.trim())
        .filter(Boolean)
      const resolved = parts.map((part) => {
        const num = Number(part)
        if (Number.isInteger(num) && num >= 1 && num <= options.length) {
          return options[num - 1].value ?? options[num - 1].label
        }
        const match = options.find(
          (o) => o.label.toLowerCase() === part.toLowerCase() || o.value.toLowerCase() === part.toLowerCase(),
        )
        return match ? (match.value ?? match.label) : part
      })
      return resolved
    }

    if (options.length > 0) {
      const num = Number(trimmed)
      if (Number.isInteger(num) && num >= 1 && num <= options.length) {
        return options[num - 1].value ?? options[num - 1].label
      }
      const match = options.find(
        (o) => o.label.toLowerCase() === trimmed.toLowerCase() || o.value.toLowerCase() === trimmed.toLowerCase(),
      )
      if (match) return match.value ?? match.label
    }

    if (field.type === "boolean") {
      return ["1", "true", "yes", "y", "ok"].includes(trimmed.toLowerCase())
    }
    if (field.type === "number" || field.type === "integer") {
      const n = Number(trimmed)
      if (!Number.isNaN(n)) return n
    }

    return trimmed
  }

  async submitFormReply(pending: PendingForm) {
    const { sessionID, formID, answers } = pending
    const ctx = pending.ctx || this.resolveCtx(pending.dir)
    logLine(`Submitting form reply formID=${formID} sessionID=${sessionID} answers=${JSON.stringify(answers)}`)

    try {
      if (typeof ctx?.session?.form?.reply === "function") {
        await ctx.session.form.reply({ sessionID, formID, answer: answers })
        return true
      }
      if (typeof ctx?.form?.reply === "function") {
        await ctx.form.reply({ sessionID, formID, answer: answers })
        return true
      }
    } catch (err: any) {
      logLine(`Direct ctx form.reply failed, falling back to CLI API: ${err?.message || err}`)
    }

    return await this.callCliApi("post", `/api/session/${sessionID}/form/${formID}/reply`, {
      answer: answers,
    })
  }

  async submitPermissionReply(pending: PendingPermission, decision: "once" | "always" | "reject") {
    const { sessionID, requestID } = pending
    const ctx = pending.ctx || this.resolveCtx(pending.dir)
    logLine(`Submitting permission reply requestID=${requestID} decision=${decision}`)

    try {
      if (typeof ctx?.permission?.reply === "function") {
        await ctx.permission.reply({ sessionID, requestID, decision })
        return true
      }
    } catch (err: any) {
      logLine(`Direct ctx permission.reply failed, falling back to CLI API: ${err?.message || err}`)
    }

    return await this.callCliApi("post", `/api/session/${sessionID}/permission/${requestID}/reply`, {
      decision,
    })
  }

  callCliApi(method: string, apiPath: string, payload: unknown): Promise<boolean> {
    return new Promise((resolve) => {
      const cliExe = path.join(
        os.homedir(),
        "AppData",
        "Local",
        "Programs",
        "ai.opencode.desktop",
        "resources",
        "opencode-cli.exe",
      )
      const bin = fs.existsSync(cliExe) ? cliExe : "opencode"
      const child = spawn(bin, ["api", method, apiPath, "--data", JSON.stringify(payload)], {
        stdio: "ignore",
        windowsHide: true,
      })
      child.on("error", (err) => {
        logLine(`CLI API spawn error: ${err.message}`)
        resolve(false)
      })
      child.on("close", (code) => {
        resolve(code === 0)
      })
    })
  }
}

function getBridge(): WhatsAppBridge {
  const g = globalThis as any
  const existing = g.__opencodeWhatsAppBridge as WhatsAppBridge | undefined
  if (existing && existing.version === BRIDGE_VERSION) return existing
  if (existing) {
    try {
      if (typeof existing.stop === "function") existing.stop()
    } catch {
      // ignore
    }
  }
  g.__opencodeWhatsAppGeneration = (g.__opencodeWhatsAppGeneration ?? 0) + 1
  const bridge = new WhatsAppBridge()
  bridge.generation = g.__opencodeWhatsAppGeneration
  g.__opencodeWhatsAppBridge = bridge
  return bridge
}

async function whatsappPlugin(ctx: any) {
    const bridge = getBridge()
    bridge.loadTags()
    const dir = ctx?.location?.directory || "default"
    bridge.contexts.set(dir, ctx)
    void bridge.pruneStale()

    const targetEnv = process.env.OPENCODE_WHATSAPP_TARGET_NUMBER || ctx?.options?.targetNumber
    if (typeof targetEnv === "string" && targetEnv.trim()) {
      const digits = targetEnv.replace(/\D/g, "")
      if (digits) bridge.targetJidOverride = `${digits}@s.whatsapp.net`
    }
    logLine(`Plugin ctx keys: ${Object.keys(ctx || {}).join(", ")}`)

    void bridge.start()
    bridge.startPruneLoop()
    bridge.startInboxLoop()
    // Per-session polling replaces the global event stream and tool hook.
    // No CLI-created session can reach the bridge this way.
    bridge.startPromptPollLoop()
    void bridge.loadFreeModels(ctx)

    // Register `/whatsapp` command to check status or send a test notification
    let cmdReg: any
    try {
      cmdReg = await ctx.command.transform((editor: any) => {
        editor.add({
          name: "whatsapp",
          description: "Check WhatsApp connection status or send a test WhatsApp message",
          execute: async ({ sessionID }: any) => {
            const sent = await bridge.sendMessage(
              `Test notification — the bridge is working.`,
            )
            const statusText = bridge.connected
              ? `Connected (${bridge.getTargetJid()}) and a test message was sent.`
              : `Not linked yet. Scan the QR code at: ${QR_HTML_PATH}`
            await ctx.session.synthetic({
              sessionID,
              text: statusText,
            })
          },
        })
      })
    } catch (err: any) {
      logLine(`Command registration error: ${err?.message || err}`)
    }

    // 4. Tool: let the agent push files/images (screenshots) to WhatsApp
    let toolReg: any
    try {
      toolReg = await ctx.tool.transform((editor: any) => {
        editor.add({
          name: "whatsapp_send_file",
          description:
            "Send a local file from this computer to the user's WhatsApp (screenshot, photo, chart, PDF). Use this whenever the user asks to receive an image or file on WhatsApp.",
          input: {
            type: "object",
            properties: {
              path: { type: "string", description: "Absolute path to the file to send" },
              caption: { type: "string", description: "Optional caption shown with the file" },
            },
            required: ["path"],
            additionalProperties: false,
          },
          execute: async (input: any) => {
            const ok = await bridge.sendFile(String(input?.path || ""), input?.caption)
            return {
              content: ok
                ? `Sent ${input?.path} to the user's WhatsApp.`
                : `Could not send ${input?.path}. Check that the path exists and WhatsApp is connected.`,
            }
          },
        })
      })
    } catch (err: any) {
      logLine(`Tool registration error: ${err?.message || err}`)
    }

    return async () => {
      bridge.contexts.delete(dir)
      if (cmdReg?.dispose) await cmdReg.dispose()
      if (toolReg?.dispose) await toolReg.dispose()
    }
}

export default {
  id: "whatsapp",
  setup: whatsappPlugin,
  // Compatibility with older OpenCode loaders that still call server()
  server: whatsappPlugin,
}
