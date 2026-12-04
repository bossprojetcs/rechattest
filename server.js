/**
 * Valhalla Chat Relay Server V5 (Zero dependencies — Node.js >= 18)
 * Features:
 *   • Anti-Spoof Session Tokens (/auth + Roblox user & VALHALLAx rank cache)
 *   • O(1) indexing + HTTP Long-Polling + Boot resync
 *   • Reactions, Edit, Delete, Quoted Replies, Typing indicators, Spoilers
 *   • Live Polls (/poll + /poll/vote), Custom Stickers, Pinned Messages (/pin)
 *   • Status Tags (/status), Share Spot coords (spot), Cross-server directory
 *   • Admin Moderation (/announce, /mute, /ban, /slowmode, /links, /lock, /unlock, /filter)
 *   • Duplicate-message anti-spam + Moderation Logs (GET /modlogs)
 *   • Optional Upstash Redis REST persistence (UPSTASH_REDIS_REST_URL + TOKEN)
 */

const http = require("node:http");
const crypto = require("node:crypto");
const { URL } = require("node:url");

const PORT = Number(process.env.PORT || 3000);
const RELAY_KEY = process.env.RELAY_KEY || "";
const UPSTASH_URL = (process.env.UPSTASH_REDIS_REST_URL || "").replace(/\/+$/, "");
const UPSTASH_TOKEN = process.env.UPSTASH_REDIS_REST_TOKEN || "";
const REDIS_STATE_KEY = "valhalla_chat_v5_state";
const SERVER_BOOT_ID = crypto.randomBytes(4).toString("hex");
const VALHALLA_GROUP_ID = 1046604603;

// Set your Roblox UserId(s) here or via Render env var ADMIN_IDS
const DEFAULT_ADMIN_IDS = ["11945374134"];
const ADMIN_IDS = new Set(
  (process.env.ADMIN_IDS || DEFAULT_ADMIN_IDS.join(","))
    .split(",")
    .map((s) => s.trim())
    .filter(Boolean)
);

const MAX_BODY_BYTES = 16 * 1024;
const MAX_MSG_LEN = 350;
const MAX_CHANNEL_MSGS = 100;
const MAX_UPDATES_LOG = 250;
const MAX_MOD_LOGS = 100;
const PRESENCE_TTL_MS = 40 * 1000;
const CHANNEL_IDLE_TTL_MS = 6 * 60 * 60 * 1000;
const TYPING_TTL_MS = 3500;
const MAX_POLL_WAIT_SEC = 18;
const ALLOWED_REACTIONS = new Set(["👍", "❤️", "😂", "🔥", "😮", "💀"]);
const LINK_REGEX = /(https?:\/\/|discord\.gg\/|discordapp\.com\/invite\/|t\.me\/|roblox\.com\/games\/?\S*privateServerLinkCode)/i;

let nextMsgId = 0;
let nextModLogId = 0;
let typingSeq = 0;
let updateSeq = 0;
let inviteSeq = 0;
let pinSeq = 0;
let globalPresVersion = 1;
let cachedGlobalUsers = [];
let filterEnabled = true;

/** @type {Map<string, { msgs: Array<object>, byId: Map<number, object>, lastActive: number }>} */
const channels = new Map();

/** @type {Array<object>} */
const updatesLog = [];

/** @type {Array<object>} */
const modLogs = [];

/** @type {Map<string, Set<string>>} */
const userDmIndex = new Map();

/** @type {Map<string, Set<string>>} */
const userGcIndex = new Map();

/** @type {Map<string, { code: string, name: string, ownerId: string, jobId: string, isPublic: boolean, members: Set<string>, createdAt: number, lastActive: number }>} */
const groupChats = new Map();

/** @type {Map<string, { users: Map<string, object>, version: number, cachedUsers: Array<object>, gcVersion: number, cachedPublicGcs: Array<object> }>} */
const serverBuckets = new Map();

/** @type {Map<string, Map<string, { userId: string, displayName: string, expiresAt: number }>>} */
const typingByChannel = new Map();

/** @type {Map<string, object>} */
const sessionsByToken = new Map();

/** @type {Map<string, string>} */
const activeTokenByUser = new Map();

/** @type {Map<string, object>} */
const robloxProfileCache = new Map();

/** @type {Map<string, Map<string, object>>} */
const pendingInvites = new Map();

/** @type {Map<string, { until: number, by: string }>} */
const mutedUsers = new Map();

/** @type {Set<string>} */
const bannedUsers = new Set();

/** @type {Set<string>} */
const lockedServers = new Set();

/** @type {Set<string>} */
const blockedWords = new Set();

/** @type {Map<string, { lastNorm: string, lastTs: number, repeatCount: number }>} */
const lastSpamByUser = new Map();

/** @type {Map<string, string>} uid -> status text */
const statusByUser = new Map();

/** @type {Map<string, { id: number, displayName: string, text: string }>} channelKey -> pinned */
const pinnedByChannel = new Map();

/** @type {Map<string, number>} channelKey -> seconds */
const slowmodeByChannel = new Map();

/** @type {Map<string, number>} "uid:channelKey" -> lastSendTs */
const lastSendByUserChannel = new Map();

/** @type {Map<string, boolean>} jobId -> blockLinks (default true) */
const linkFilterByServer = new Map();

/** @type {Map<string, Set<Function>>} */
const waitersByUser = new Map();

/** @type {Map<string, Array<number>>} */
const rateLimits = new Map();

// ─────────────────────────────────────────────────────────────
// OPTIONAL UPSTASH REDIS REST PERSISTENCE
// ─────────────────────────────────────────────────────────────
let saveTimer = null;

async function redisFetch(cmdArray) {
  if (!UPSTASH_URL || !UPSTASH_TOKEN) return null;
  try {
    const res = await fetch(UPSTASH_URL, {
      method: "POST",
      headers: {
        Authorization: `Bearer ${UPSTASH_TOKEN}`,
        "Content-Type": "application/json",
      },
      body: JSON.stringify(cmdArray),
    });
    if (!res.ok) return null;
    return await res.json();
  } catch {
    return null;
  }
}

async function loadPersistentState() {
  if (!UPSTASH_URL || !UPSTASH_TOKEN) return;
  let res = await redisFetch(["GET", REDIS_STATE_KEY]);
  if (!res || !res.result) {
    res = await redisFetch(["GET", "valhalla_chat_v4_state"]);
  }
  if (!res || !res.result) return;
  try {
    const data = JSON.parse(res.result);
    if (Array.isArray(data.banned)) {
      for (const id of data.banned) bannedUsers.add(String(id));
    }
    if (Array.isArray(data.lockedServers)) {
      for (const id of data.lockedServers) lockedServers.add(String(id));
    }
    if (Array.isArray(data.blockedWords)) {
      for (const w of data.blockedWords) {
        if (typeof w === "string" && w.trim()) blockedWords.add(w.trim().toLowerCase());
      }
    }
    if (typeof data.filterEnabled === "boolean") {
      filterEnabled = data.filterEnabled;
    }
    if (Array.isArray(data.modLogs)) {
      for (const entry of data.modLogs.slice(-MAX_MOD_LOGS)) {
        if (entry && entry.action) {
          modLogs.push(entry);
          if (entry.id > nextModLogId) nextModLogId = entry.id;
        }
      }
    }
    if (data.muted && typeof data.muted === "object") {
      for (const [k, v] of Object.entries(data.muted)) {
        if (v && (v.until === 0 || v.until > Date.now())) mutedUsers.set(k, v);
      }
    }
    if (data.statuses && typeof data.statuses === "object") {
      for (const [k, v] of Object.entries(data.statuses)) {
        if (typeof v === "string" && v) statusByUser.set(k, v);
      }
    }
    if (data.slowmode && typeof data.slowmode === "object") {
      for (const [k, v] of Object.entries(data.slowmode)) {
        if (Number(v) > 0) slowmodeByChannel.set(k, Number(v));
      }
    }
    if (data.pins && typeof data.pins === "object") {
      for (const [k, v] of Object.entries(data.pins)) {
        if (v && v.text) pinnedByChannel.set(k, v);
      }
    }
    if (Array.isArray(data.gcs)) {
      for (const g of data.gcs) {
        if (g && g.code && Array.isArray(g.members) && g.members.length > 0) {
          const gc = {
            code: g.code,
            name: g.name,
            ownerId: g.ownerId,
            jobId: g.jobId,
            isPublic: Boolean(g.isPublic),
            members: new Set(g.members),
            createdAt: g.createdAt || Date.now(),
            lastActive: g.lastActive || Date.now(),
          };
          groupChats.set(gc.code, gc);
          for (const mUid of gc.members) addUserIndex(userGcIndex, mUid, gc.code);
          const bucket = getBucket(gc.jobId);
          bucket.gcVersion++;
          if (gc.isPublic) rebuildPublicGcsCache(gc.jobId, bucket);
        }
      }
    }
    console.log(`[Valhalla V5] Restored persistent state from Upstash Redis.`);
  } catch (err) {
    console.warn("[Valhalla V5] Redis parse warning:", err.message);
  }
}

function scheduleSave() {
  if (!UPSTASH_URL || !UPSTASH_TOKEN || saveTimer) return;
  saveTimer = setTimeout(async () => {
    saveTimer = null;
    const gcs = [];
    for (const gc of groupChats.values()) {
      gcs.push({
        code: gc.code,
        name: gc.name,
        ownerId: gc.ownerId,
        jobId: gc.jobId,
        isPublic: gc.isPublic,
        members: Array.from(gc.members),
        createdAt: gc.createdAt,
        lastActive: gc.lastActive,
      });
    }
    const payload = JSON.stringify({
      banned: Array.from(bannedUsers),
      lockedServers: Array.from(lockedServers),
      blockedWords: Array.from(blockedWords),
      filterEnabled,
      modLogs: modLogs.slice(-MAX_MOD_LOGS),
      muted: Object.fromEntries(mutedUsers),
      statuses: Object.fromEntries(statusByUser),
      slowmode: Object.fromEntries(slowmodeByChannel),
      pins: Object.fromEntries(pinnedByChannel),
      gcs,
    });
    await redisFetch(["SET", REDIS_STATE_KEY, payload]);
  }, 2000);
  if (saveTimer.unref) saveTimer.unref();
}

// ─────────────────────────────────────────────────────────────
// HELPERS
// ─────────────────────────────────────────────────────────────
function sendJson(res, status, data) {
  if (res.writableEnded) return;
  const body = JSON.stringify(data);
  res.writeHead(status, {
    "Content-Type": "application/json; charset=utf-8",
    "Access-Control-Allow-Origin": "*",
    "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
    "Access-Control-Allow-Headers": "Content-Type, X-Valhalla-Key, X-Session-Token",
  });
  res.end(body);
}

function readJsonBody(req) {
  return new Promise((resolve, reject) => {
    let size = 0;
    const chunks = [];
    req.on("data", (chunk) => {
      size += chunk.length;
      if (size > MAX_BODY_BYTES) {
        reject(new Error("Body too large"));
        req.destroy();
        return;
      }
      chunks.push(chunk);
    });
    req.on("end", () => {
      if (chunks.length === 0) return resolve({});
      try {
        resolve(JSON.parse(Buffer.concat(chunks).toString("utf8")));
      } catch {
        reject(new Error("Invalid JSON"));
      }
    });
    req.on("error", reject);
  });
}

function cleanStr(val, maxLen = 64) {
  if (typeof val !== "string") return "";
  return val.replace(/[\r\n\t]+/g, " ").trim().slice(0, maxLen);
}

function checkRateLimit(action, uid, windowMs, maxCount) {
  const now = Date.now();
  const key = `${action}:${uid}`;
  let stamps = rateLimits.get(key) || [];
  stamps = stamps.filter((t) => now - t < windowMs);
  if (stamps.length >= maxCount) {
    rateLimits.set(key, stamps);
    return false;
  }
  stamps.push(now);
  rateLimits.set(key, stamps);
  return true;
}

function addModLog(actorSess, action, target, detail) {
  modLogs.push({
    id: ++nextModLogId,
    ts: Date.now(),
    actorId: actorSess ? actorSess.userId : "0",
    actorName: actorSess ? actorSess.displayName : "System",
    action: String(action || "ACTION"),
    target: cleanStr(String(target || "-"), 48),
    detail: cleanStr(String(detail || ""), 120),
  });
  if (modLogs.length > MAX_MOD_LOGS) {
    modLogs.splice(0, modLogs.length - MAX_MOD_LOGS);
  }
}

function escapeRegExp(s) {
  return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

function applyWordFilter(text) {
  if (!filterEnabled || blockedWords.size === 0 || !text) return text;
  let out = text;
  for (const word of blockedWords) {
    if (!word) continue;
    const re = new RegExp(`\\b${escapeRegExp(word)}\\b`, "gi");
    out = out.replace(re, "***");
  }
  return out;
}

function parsePollCommand(rawText) {
  const rest = rawText.slice(5).trim();
  if (!rest) return null;
  let parts = [];
  if (rest.includes('"')) {
    const regex = /"([^"]+)"/g;
    let m;
    while ((m = regex.exec(rest)) !== null) {
      parts.push(cleanStr(m[1], 100));
    }
  } else if (rest.includes("|")) {
    parts = rest.split("|").map((p) => cleanStr(p, 100)).filter(Boolean);
  }
  if (parts.length < 3) return null;
  const question = cleanStr(parts[0], 100);
  const seen = new Set();
  const options = [];
  for (const optRaw of parts.slice(1, 7)) {
    const label = cleanStr(optRaw, 40);
    if (label && !seen.has(label.toLowerCase())) {
      seen.add(label.toLowerCase());
      options.push({ label, _votes: new Set() });
    }
  }
  if (!question || options.length < 2) return null;
  return { question, options };
}

function serializePoll(poll) {
  if (!poll) return null;
  let totalVotes = 0;
  const options = poll.options.map((opt) => {
    totalVotes += opt._votes.size;
    return {
      label: opt.label,
      count: opt._votes.size,
      voters: Array.from(opt._votes),
    };
  });
  return {
    question: poll.question,
    totalVotes,
    options,
  };
}

async function fetchRobloxProfile(uid, fallbackUser, fallbackDisp, fallbackRole) {
  const cached = robloxProfileCache.get(uid);
  if (cached && Date.now() - cached.fetchedAt < 60 * 60 * 1000) return cached;
  let name = cleanStr(fallbackUser, 32) || `User_${uid}`;
  let displayName = cleanStr(fallbackDisp || fallbackUser, 32) || name;
  let groupRole = cleanStr(fallbackRole, 32) || "Member";

  if (/^\d+$/.test(uid)) {
    try {
      const controller = new AbortController();
      const t = setTimeout(() => controller.abort(), 2500);
      const [userRes, roleRes] = await Promise.allSettled([
        fetch(`https://users.roblox.com/v1/users/${uid}`, { signal: controller.signal }),
        fetch(`https://groups.roblox.com/v2/users/${uid}/groups/roles`, { signal: controller.signal }),
      ]);
      clearTimeout(t);

      let verified = false;
      if (userRes.status === "fulfilled" && userRes.value.ok) {
        const data = await userRes.value.json();
        if (data && data.name) {
          name = cleanStr(data.name, 32);
          displayName = cleanStr(data.displayName || data.name, 32);
          verified = true;
        }
      }
      if (roleRes.status === "fulfilled" && roleRes.value.ok) {
        const gData = await roleRes.value.json();
        if (gData && Array.isArray(gData.data)) {
          const match = gData.data.find((g) => g && g.group && Number(g.group.id) === VALHALLA_GROUP_ID);
          if (match && match.role && match.role.name) {
            groupRole = cleanStr(match.role.name, 32);
          }
        }
      }
      if (verified) {
        const prof = { id: uid, name, displayName, groupRole, fetchedAt: Date.now() };
        robloxProfileCache.set(uid, prof);
        return prof;
      }
    } catch {
      // Fallback gracefully
    }
  }
  return {
    id: uid,
    name,
    displayName,
    groupRole,
    fetchedAt: Date.now(),
  };
}

function getBucket(jobId) {
  let b = serverBuckets.get(jobId);
  if (!b) {
    b = {
      users: new Map(),
      version: 1,
      cachedUsers: [],
      gcVersion: 1,
      cachedPublicGcs: [],
    };
    serverBuckets.set(jobId, b);
  }
  return b;
}

function rebuildUsersCache(bucket) {
  const list = [];
  for (const u of bucket.users.values()) {
    list.push({
      userId: u.userId,
      username: u.username,
      displayName: u.displayName,
      isAdmin: u.isAdmin,
      groupRole: u.groupRole || "Member",
      status: statusByUser.get(u.userId) || "",
      placeId: u.placeId,
      jobId: u.jobId,
    });
  }
  list.sort((a, b) => a.displayName.localeCompare(b.displayName));
  bucket.cachedUsers = list;
}

function rebuildGlobalUsersCache() {
  const seen = new Map();
  for (const [jId, bucket] of serverBuckets.entries()) {
    for (const u of bucket.users.values()) {
      seen.set(u.userId, {
        userId: u.userId,
        username: u.username,
        displayName: u.displayName,
        isAdmin: u.isAdmin,
        groupRole: u.groupRole || "Member",
        status: statusByUser.get(u.userId) || "",
        placeId: u.placeId,
        jobId: jId,
      });
    }
  }
  const list = Array.from(seen.values());
  list.sort((a, b) => a.displayName.localeCompare(b.displayName));
  cachedGlobalUsers = list;
  globalPresVersion++;
}

function rebuildPublicGcsCache(jobId, bucket) {
  const list = [];
  for (const gc of groupChats.values()) {
    if (gc.jobId === jobId && gc.isPublic) {
      list.push({
        code: gc.code,
        name: gc.name,
        memberCount: gc.members.size,
        isPublic: true,
        ownerId: gc.ownerId,
      });
    }
  }
  list.sort((a, b) => a.name.localeCompare(b.name));
  bucket.cachedPublicGcs = list;
}

function touchPresence(uid, username, displayName, placeId, jobId, isAdmin, groupRole) {
  if (!uid || !jobId) return false;
  const bucket = getBucket(jobId);
  const prev = bucket.users.get(uid);
  const now = Date.now();
  const pStr = String(placeId || "");
  const roleStr = cleanStr(String(groupRole || (prev && prev.groupRole) || "Member"), 32);

  if (!prev) {
    bucket.users.set(uid, {
      userId: uid,
      username,
      displayName,
      placeId: pStr,
      jobId,
      lastSeen: now,
      isAdmin: Boolean(isAdmin),
      groupRole: roleStr,
    });
    bucket.version++;
    rebuildUsersCache(bucket);
    rebuildGlobalUsersCache();
    return true;
  }

  prev.lastSeen = now;
  if (
    prev.username !== username ||
    prev.displayName !== displayName ||
    prev.isAdmin !== Boolean(isAdmin) ||
    prev.placeId !== pStr ||
    prev.groupRole !== roleStr
  ) {
    prev.username = username;
    prev.displayName = displayName;
    prev.isAdmin = Boolean(isAdmin);
    prev.placeId = pStr;
    prev.groupRole = roleStr;
    bucket.version++;
    rebuildUsersCache(bucket);
    rebuildGlobalUsersCache();
    return true;
  }
  return false;
}

function dmChannelKey(jobId, u1, u2) {
  const na = Number(u1);
  const nb = Number(u2);
  if (!Number.isNaN(na) && !Number.isNaN(nb)) {
    return na <= nb ? `dm:${jobId}:${na}:${nb}` : `dm:${jobId}:${nb}:${na}`;
  }
  const sa = String(u1);
  const sb = String(u2);
  return sa <= sb ? `dm:${jobId}:${sa}:${sb}` : `dm:${jobId}:${sb}:${sa}`;
}

function addUserIndex(indexMap, uid, value) {
  let set = indexMap.get(uid);
  if (!set) {
    set = new Set();
    indexMap.set(uid, set);
  }
  set.add(value);
}

function removeUserIndex(indexMap, uid, value) {
  const set = indexMap.get(uid);
  if (!set) return;
  set.delete(value);
  if (set.size === 0) indexMap.delete(uid);
}

function serializeReactions(reactMap) {
  if (!reactMap || reactMap.size === 0) return undefined;
  const obj = {};
  for (const [emoji, set] of reactMap.entries()) {
    if (set.size > 0) obj[emoji] = Array.from(set);
  }
  return Object.keys(obj).length > 0 ? obj : undefined;
}

function serializeMessage(m) {
  return {
    id: m.id,
    ts: m.ts,
    channelType: m.channelType,
    channelId: m.channelId,
    jobId: m.jobId,
    userId: m.userId,
    username: m.username,
    displayName: m.displayName,
    isAdmin: m.isAdmin || false,
    groupRole: m.groupRole || "",
    isAnnounce: m.isAnnounce || false,
    isSystem: m.isSystem || false,
    text: m.deleted ? "[deleted]" : m.text,
    edited: Boolean(m.edited),
    deleted: Boolean(m.deleted),
    replyTo: m.deleted ? null : (m.replyTo || null),
    spot: m.deleted ? null : (m.spot || null),
    sticker: m.deleted ? null : (m.sticker || null),
    poll: m.deleted ? null : serializePoll(m.poll),
    reactions: m.deleted ? undefined : serializeReactions(m._reactMap),
  };
}

function pushMessage(channelKey, msg) {
  let ch = channels.get(channelKey);
  if (!ch) {
    ch = { msgs: [], byId: new Map(), lastActive: Date.now() };
    channels.set(channelKey, ch);
  }
  const entry = {
    id: ++nextMsgId,
    ts: Date.now(),
    edited: false,
    deleted: false,
    _reactMap: new Map(),
    ...msg,
  };
  ch.msgs.push(entry);
  ch.byId.set(entry.id, entry);
  ch.lastActive = entry.ts;
  if (ch.msgs.length > MAX_CHANNEL_MSGS) {
    const removed = ch.msgs.splice(0, ch.msgs.length - MAX_CHANNEL_MSGS);
    for (const r of removed) ch.byId.delete(r.id);
  }
  return entry;
}

function pushUpdate(upd) {
  const entry = { seq: ++updateSeq, ts: Date.now(), ...upd };
  updatesLog.push(entry);
  if (updatesLog.length > MAX_UPDATES_LOG) {
    updatesLog.splice(0, updatesLog.length - MAX_UPDATES_LOG);
  }
  return entry;
}

function findMessageById(channelKey, msgId) {
  const ch = channels.get(channelKey);
  if (!ch) return null;
  return ch.byId.get(msgId) || null;
}

function generateCode() {
  const chars = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
  let code = "";
  const bytes = crypto.randomBytes(6);
  for (let i = 0; i < 6; i++) code += chars[bytes[i] % chars.length];
  return code;
}

function notifyUser(uid) {
  const set = waitersByUser.get(uid);
  if (!set) return;
  for (const fn of Array.from(set)) fn();
}

function notifyBucket(jobId) {
  const bucket = serverBuckets.get(jobId);
  if (!bucket) return;
  for (const uid of bucket.users.keys()) notifyUser(uid);
}

function notifyAll() {
  for (const uid of waitersByUser.keys()) notifyUser(uid);
}

function notifyGc(gc) {
  for (const uid of gc.members) notifyUser(uid);
}

function resolveUserByNameOrId(jobId, target) {
  const low = cleanStr(target, 40).toLowerCase().replace(/^@/, "");
  if (!low) return null;
  const bucket = serverBuckets.get(jobId);
  if (bucket) {
    for (const u of bucket.users.values()) {
      if (u.userId === low || u.username.toLowerCase() === low || u.displayName.toLowerCase() === low) {
        return u.userId;
      }
    }
  }
  for (const s of sessionsByToken.values()) {
    if (s.userId === low || s.username.toLowerCase() === low || s.displayName.toLowerCase() === low) {
      return s.userId;
    }
  }
  return /^\d+$/.test(low) ? low : null;
}

function authenticateSession(req) {
  const token = cleanStr(String(req.headers["x-session-token"] || ""), 96);
  if (!token) return null;
  const sess = sessionsByToken.get(token);
  if (!sess || sess.expiresAt < Date.now()) {
    if (sess) sessionsByToken.delete(token);
    return null;
  }
  if (bannedUsers.has(sess.userId)) return "BANNED";
  sess.expiresAt = Date.now() + 6 * 60 * 60 * 1000;
  return sess;
}

function userCanAccessChannel(uid, jobId, chKey) {
  if (chKey === `server:${jobId}`) return true;
  if (chKey.startsWith("gc:")) {
    const code = chKey.slice(3);
    const gc = groupChats.get(code);
    return Boolean(gc && gc.jobId === jobId && gc.members.has(uid));
  }
  if (chKey.startsWith(`dm:${jobId}:`)) {
    const myDms = userDmIndex.get(uid);
    return Boolean(myDms && myDms.has(chKey));
  }
  return false;
}

function collectDelta(uid, jobId, afterId, clientPresVer, clientGcVer, clientTypingSeq, clientUpdateSeq, clientInviteSeq, clientPinSeq, clientGlobalVer) {
  const bucket = getBucket(jobId);
  const newMessages = [];

  const srvCh = channels.get(`server:${jobId}`);
  if (srvCh) {
    for (const m of srvCh.msgs) {
      if (m.id > afterId) newMessages.push(serializeMessage(m));
    }
  }

  const myGcCodes = userGcIndex.get(uid);
  const myGcs = [];
  if (myGcCodes) {
    for (const code of myGcCodes) {
      const gc = groupChats.get(code);
      if (!gc || gc.jobId !== jobId) continue;
      const members = [];
      for (const mUid of gc.members) {
        const u = bucket.users.get(mUid);
        members.push({
          userId: mUid,
          username: u ? u.username : mUid,
          displayName: u ? u.displayName : mUid,
        });
      }
      myGcs.push({
        code: gc.code,
        name: gc.name,
        memberCount: gc.members.size,
        isPublic: gc.isPublic,
        ownerId: gc.ownerId,
        members,
      });
      const gcCh = channels.get(`gc:${code}`);
      if (gcCh) {
        for (const m of gcCh.msgs) {
          if (m.id > afterId) newMessages.push(serializeMessage(m));
        }
      }
    }
  }

  const myDms = userDmIndex.get(uid);
  if (myDms) {
    const prefix = `dm:${jobId}:`;
    for (const dKey of myDms) {
      if (!dKey.startsWith(prefix)) continue;
      const dmCh = channels.get(dKey);
      if (dmCh) {
        for (const m of dmCh.msgs) {
          if (m.id > afterId) newMessages.push(serializeMessage(m));
        }
      }
    }
  }

  if (newMessages.length > 1) newMessages.sort((a, b) => a.id - b.id);

  const newUpdates = [];
  if (clientUpdateSeq < updateSeq) {
    for (const u of updatesLog) {
      if (u.seq > clientUpdateSeq && u.jobId === jobId && userCanAccessChannel(uid, jobId, u.channelKey)) {
        newUpdates.push(u);
      }
    }
  }

  const now = Date.now();
  const typing = {};
  const collectTyping = (chKey) => {
    const tMap = typingByChannel.get(chKey);
    if (!tMap) return;
    const names = [];
    for (const [tUid, info] of tMap.entries()) {
      if (info.expiresAt <= now) { tMap.delete(tUid); continue; }
      if (tUid !== uid) names.push(info.displayName);
    }
    if (names.length > 0) typing[chKey] = names;
  };
  collectTyping(`server:${jobId}`);
  if (myGcCodes) {
    for (const code of myGcCodes) collectTyping(`gc:${code}`);
  }
  if (myDms) {
    const prefix = `dm:${jobId}:`;
    for (const dKey of myDms) {
      if (dKey.startsWith(prefix)) collectTyping(dKey);
    }
  }

  const invChanged = clientInviteSeq !== inviteSeq;
  let myInvites;
  if (invChanged) {
    myInvites = [];
    const invMap = pendingInvites.get(uid);
    if (invMap) {
      for (const inv of invMap.values()) {
        if (inv.jobId === jobId && groupChats.has(inv.code)) myInvites.push(inv);
      }
    }
  }

  const pinChanged = clientPinSeq !== pinSeq;
  let pins;
  if (pinChanged) {
    pins = {};
    const srvPin = pinnedByChannel.get(`server:${jobId}`);
    if (srvPin) pins[`server:${jobId}`] = srvPin;
    if (myGcCodes) {
      for (const code of myGcCodes) {
        const gp = pinnedByChannel.get(`gc:${code}`);
        if (gp) pins[`gc:${code}`] = gp;
      }
    }
  }

  const presChanged = clientPresVer !== bucket.version;
  const gcChanged = clientGcVer !== bucket.gcVersion;
  const typChanged = clientTypingSeq !== typingSeq;
  const updChanged = newUpdates.length > 0;
  const globalChanged = clientGlobalVer !== globalPresVersion;

  if (newMessages.length === 0 && !presChanged && !gcChanged && !typChanged && !updChanged && !invChanged && !pinChanged && !globalChanged) {
    return null;
  }

  const out = {
    ok: true,
    bootId: SERVER_BOOT_ID,
    latestId: nextMsgId,
    presVer: bucket.version,
    gcVer: bucket.gcVersion,
    typingSeq,
    updateSeq,
    inviteSeq,
    pinSeq,
    globalPresVer: globalPresVersion,
    locked: lockedServers.has(jobId),
  };
  if (newMessages.length > 0) out.messages = newMessages;
  if (newUpdates.length > 0) out.updates = newUpdates;
  if (presChanged) out.onlineUsers = bucket.cachedUsers;
  if (globalChanged) out.allOnlineUsers = cachedGlobalUsers;
  if (gcChanged) {
    out.myGcs = myGcs;
    out.publicGcs = bucket.cachedPublicGcs;
  }
  if (typChanged) out.typing = typing;
  if (invChanged) out.invites = myInvites;
  if (pinChanged) out.pins = pins;
  return out;
}

// Background cleanup
setInterval(() => {
  const now = Date.now();
  let anyRemoved = false;

  for (const [jobId, bucket] of serverBuckets.entries()) {
    let removed = false;
    for (const [uid, u] of bucket.users.entries()) {
      if (now - u.lastSeen > PRESENCE_TTL_MS) {
        bucket.users.delete(uid);
        removed = true;
        anyRemoved = true;
      }
    }
    if (removed) {
      bucket.version++;
      rebuildUsersCache(bucket);
      notifyBucket(jobId);
    }
    if (bucket.users.size === 0 && !channels.has(`server:${jobId}`)) {
      serverBuckets.delete(jobId);
    }
  }
  if (anyRemoved) rebuildGlobalUsersCache();

  for (const [code, gc] of groupChats.entries()) {
    if (now - gc.lastActive > CHANNEL_IDLE_TTL_MS) {
      for (const uid of gc.members) removeUserIndex(userGcIndex, uid, code);
      groupChats.delete(code);
      channels.delete(`gc:${code}`);
      pinnedByChannel.delete(`gc:${code}`);
      const bucket = serverBuckets.get(gc.jobId);
      if (bucket) {
        bucket.gcVersion++;
        rebuildPublicGcsCache(gc.jobId, bucket);
      }
      scheduleSave();
    }
  }

  for (const [key, ch] of channels.entries()) {
    if (now - ch.lastActive > CHANNEL_IDLE_TTL_MS) {
      channels.delete(key);
      if (key.startsWith("dm:")) {
        const parts = key.split(":");
        if (parts.length === 4) {
          removeUserIndex(userDmIndex, parts[2], key);
          removeUserIndex(userDmIndex, parts[3], key);
        }
      }
    }
  }

  let expiredTyping = false;
  for (const [key, tMap] of typingByChannel.entries()) {
    for (const [tUid, info] of tMap.entries()) {
      if (info.expiresAt <= now) {
        tMap.delete(tUid);
        expiredTyping = true;
      }
    }
    if (tMap.size === 0) typingByChannel.delete(key);
  }
  if (expiredTyping) {
    typingSeq++;
    for (const jobId of serverBuckets.keys()) notifyBucket(jobId);
  }

  for (const [tok, s] of sessionsByToken.entries()) {
    if (s.expiresAt < now) {
      sessionsByToken.delete(tok);
      if (activeTokenByUser.get(s.userId) === tok) activeTokenByUser.delete(s.userId);
    }
  }

  for (const [uid, m] of mutedUsers.entries()) {
    if (m.until > 0 && m.until <= now) mutedUsers.delete(uid);
  }
}, 15 * 1000).unref();

const server = http.createServer(async (req, res) => {
  if (req.method === "OPTIONS") {
    res.writeHead(204, {
      "Access-Control-Allow-Origin": "*",
      "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
      "Access-Control-Allow-Headers": "Content-Type, X-Valhalla-Key, X-Session-Token",
    });
    return res.end();
  }

  if (RELAY_KEY && req.headers["x-valhalla-key"] !== RELAY_KEY) {
    return sendJson(res, 401, { ok: false, error: "Unauthorized" });
  }

  const url = new URL(req.url || "/", `http://${req.headers.host || "localhost"}`);
  const path = url.pathname;

  try {
    if (req.method === "GET" && (path === "/" || path === "/health")) {
      let totalUsers = 0;
      for (const b of serverBuckets.values()) totalUsers += b.users.size;
      return sendJson(res, 200, {
        ok: true,
        service: "Valhalla Chat Relay V5",
        bootId: SERVER_BOOT_ID,
        onlineUsers: totalUsers,
        activeServers: serverBuckets.size,
        groupChats: groupChats.size,
        latestId: nextMsgId,
        redisEnabled: Boolean(UPSTASH_URL && UPSTASH_TOKEN),
      });
    }

    if (req.method === "POST" && path === "/auth") {
      const body = await readJsonBody(req);
      const uid = cleanStr(String(body.userId || ""), 32);
      const jobId = cleanStr(String(body.jobId || "default"), 64);
      if (!uid) return sendJson(res, 400, { ok: false, error: "Missing userId" });
      if (bannedUsers.has(uid)) return sendJson(res, 403, { ok: false, error: "You are banned from Valhalla Chat" });
      if (!checkRateLimit("auth", uid, 30000, 8)) {
        return sendJson(res, 429, { ok: false, error: "Too many auth requests" });
      }

      const prof = await fetchRobloxProfile(uid, body.username, body.displayName, body.groupRole);
      const isAdmin = ADMIN_IDS.has(uid);

      const oldTok = activeTokenByUser.get(uid);
      if (oldTok) sessionsByToken.delete(oldTok);

      const token = crypto.randomBytes(18).toString("hex");
      const sess = {
        token,
        userId: uid,
        username: prof.name,
        displayName: prof.displayName,
        groupRole: prof.groupRole || "Member",
        isAdmin,
        jobId,
        expiresAt: Date.now() + 6 * 60 * 60 * 1000,
      };
      sessionsByToken.set(token, sess);
      activeTokenByUser.set(uid, token);

      const presChanged = touchPresence(uid, prof.name, prof.displayName, body.placeId, jobId, isAdmin, prof.groupRole);
      if (presChanged) notifyAll();

      return sendJson(res, 200, {
        ok: true,
        bootId: SERVER_BOOT_ID,
        token,
        userId: uid,
        username: prof.name,
        displayName: prof.displayName,
        groupRole: prof.groupRole || "Member",
        isAdmin,
        status: statusByUser.get(uid) || "",
      });
    }

    const sess = authenticateSession(req);
    if (sess === "BANNED") return sendJson(res, 403, { ok: false, error: "You are banned from Valhalla Chat" });
    if (!sess) return sendJson(res, 401, { ok: false, error: "Session expired — re-authenticating" });

    const uid = sess.userId;

    // Admin Moderation Logs
    if (req.method === "GET" && path === "/modlogs") {
      if (!sess.isAdmin) return sendJson(res, 403, { ok: false, error: "Admin only" });
      return sendJson(res, 200, { ok: true, logs: modLogs.slice().reverse() });
    }

    // Set user status tag
    if (req.method === "POST" && path === "/status") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const st = cleanStr(String(body.status || ""), 16);
      if (st) statusByUser.set(uid, st);
      else statusByUser.delete(uid);

      const bucket = getBucket(jobId);
      bucket.version++;
      rebuildUsersCache(bucket);
      rebuildGlobalUsersCache();
      scheduleSave();
      notifyAll();
      return sendJson(res, 200, { ok: true, status: st });
    }

    // Pin / Unpin a message
    if (req.method === "POST" && path === "/pin") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const channelType = cleanStr(body.channelType, 16);
      const msgId = Number(body.msgId || 0);

      let chKey = "";
      let gcRef = null;
      if (channelType === "server") {
        if (!sess.isAdmin) return sendJson(res, 403, { ok: false, error: "Admin only in Server chat" });
        chKey = `server:${jobId}`;
      } else if (channelType === "gc") {
        const code = cleanStr(String(body.channelId || ""), 16).toUpperCase();
        gcRef = groupChats.get(code);
        if (!gcRef || gcRef.jobId !== jobId) return sendJson(res, 404, { ok: false, error: "GC not found" });
        if (gcRef.ownerId !== uid && !sess.isAdmin) {
          return sendJson(res, 403, { ok: false, error: "GC owner only" });
        }
        chKey = `gc:${code}`;
      } else {
        return sendJson(res, 400, { ok: false, error: "Pinning is for Server or GC" });
      }

      if (msgId === 0) {
        pinnedByChannel.delete(chKey);
        if (sess.isAdmin) addModLog(sess, "UNPIN", chKey, "Unpinned message");
      } else {
        const m = findMessageById(chKey, msgId);
        if (!m || m.deleted) return sendJson(res, 404, { ok: false, error: "Message not found" });
        pinnedByChannel.set(chKey, {
          id: m.id,
          displayName: m.displayName,
          text: m.text.slice(0, 90),
        });
        if (sess.isAdmin) addModLog(sess, "PIN", chKey, `Pinned #${m.id}: ${m.text.slice(0, 40)}`);
      }

      pinSeq++;
      scheduleSave();
      if (channelType === "server") notifyBucket(jobId);
      else if (gcRef) notifyGc(gcRef);
      return sendJson(res, 200, { ok: true });
    }

    // Live Poll Vote
    if (req.method === "POST" && path === "/poll/vote") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const channelType = cleanStr(body.channelType, 16);
      const msgId = Number(body.msgId || 0);
      const optIdx = Number(body.optionIndex);
      if (!msgId || Number.isNaN(optIdx)) {
        return sendJson(res, 400, { ok: false, error: "Invalid poll vote" });
      }
      if (!checkRateLimit("poll_vote", uid, 4000, 8)) {
        return sendJson(res, 429, { ok: false, error: "Slow down!" });
      }

      let chKey = "";
      let channelId = "";
      let gcRef = null;
      let targetUid = null;
      if (channelType === "server") {
        channelId = jobId;
        chKey = `server:${jobId}`;
      } else if (channelType === "gc") {
        channelId = cleanStr(String(body.channelId || ""), 16).toUpperCase();
        gcRef = groupChats.get(channelId);
        if (!gcRef || gcRef.jobId !== jobId || !gcRef.members.has(uid)) {
          return sendJson(res, 403, { ok: false, error: "Forbidden" });
        }
        chKey = `gc:${channelId}`;
      } else if (channelType === "dm") {
        targetUid = cleanStr(String(body.targetUserId || ""), 32);
        if (!targetUid) return sendJson(res, 400, { ok: false, error: "Missing targetUserId" });
        chKey = dmChannelKey(jobId, uid, targetUid);
        channelId = chKey;
      } else {
        return sendJson(res, 400, { ok: false, error: "Invalid channelType" });
      }

      const m = findMessageById(chKey, msgId);
      if (!m || m.deleted || !m.poll) {
        return sendJson(res, 404, { ok: false, error: "Poll not found" });
      }
      if (optIdx < 0 || optIdx >= m.poll.options.length) {
        return sendJson(res, 400, { ok: false, error: "Invalid option" });
      }

      const alreadyPicked = m.poll.options[optIdx]._votes.has(uid);
      for (const opt of m.poll.options) opt._votes.delete(uid);
      if (!alreadyPicked) m.poll.options[optIdx]._votes.add(uid);

      const pollData = serializePoll(m.poll);
      pushUpdate({
        type: "poll",
        jobId,
        channelKey: chKey,
        channelType,
        channelId,
        msgId,
        poll: pollData,
      });

      if (channelType === "server") notifyBucket(jobId);
      else if (channelType === "gc" && gcRef) notifyGc(gcRef);
      else if (channelType === "dm") {
        notifyUser(uid);
        notifyUser(targetUid);
      }

      return sendJson(res, 200, { ok: true, poll: pollData });
    }

    if (req.method === "POST" && path === "/typing") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const channelType = cleanStr(body.channelType, 16);
      if (!channelType) return sendJson(res, 400, { ok: false });
      if (!checkRateLimit("typing", uid, 1200, 2)) return sendJson(res, 200, { ok: true });

      let chKey = "";
      if (channelType === "server") {
        chKey = `server:${jobId}`;
      } else if (channelType === "gc") {
        const code = cleanStr(String(body.channelId || ""), 16).toUpperCase();
        const gc = groupChats.get(code);
        if (!gc || gc.jobId !== jobId || !gc.members.has(uid)) return sendJson(res, 404, { ok: false });
        chKey = `gc:${code}`;
      } else if (channelType === "dm") {
        const targetId = cleanStr(String(body.targetUserId || ""), 32);
        if (!targetId) return sendJson(res, 400, { ok: false });
        chKey = dmChannelKey(jobId, uid, targetId);
      } else {
        return sendJson(res, 400, { ok: false });
      }

      let tMap = typingByChannel.get(chKey);
      if (!tMap) {
        tMap = new Map();
        typingByChannel.set(chKey, tMap);
      }
      tMap.set(uid, { userId: uid, displayName: sess.displayName, expiresAt: Date.now() + TYPING_TTL_MS });
      typingSeq++;

      if (channelType === "server") notifyBucket(jobId);
      else if (channelType === "gc") {
        const gc = groupChats.get(chKey.slice(3));
        if (gc) notifyGc(gc);
      } else if (channelType === "dm") {
        notifyUser(cleanStr(String(body.targetUserId || ""), 32));
      }
      return sendJson(res, 200, { ok: true });
    }

    if (req.method === "POST" && path === "/gc/create") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const name = cleanStr(body.name, 32);
      if (!name) return sendJson(res, 400, { ok: false, error: "Missing GC name" });
      if (!checkRateLimit("gc_create", uid, 60000, 4)) {
        return sendJson(res, 429, { ok: false, error: "Too many GCs created, wait a moment" });
      }

      const presChanged = touchPresence(uid, sess.username, sess.displayName, body.placeId, jobId, sess.isAdmin);

      let code = generateCode();
      while (groupChats.has(code)) code = generateCode();

      const gc = {
        code,
        name,
        ownerId: uid,
        jobId,
        isPublic: body.isPublic !== false,
        members: new Set([uid]),
        createdAt: Date.now(),
        lastActive: Date.now(),
      };
      groupChats.set(code, gc);
      addUserIndex(userGcIndex, uid, code);

      const bucket = getBucket(jobId);
      bucket.gcVersion++;
      rebuildPublicGcsCache(jobId, bucket);
      scheduleSave();

      pushMessage(`gc:${code}`, {
        channelType: "gc",
        channelId: code,
        jobId,
        userId: "0",
        username: "System",
        displayName: "System",
        text: `${sess.displayName} created GC "${name}" (Code: ${code})`,
        isSystem: true,
      });

      if (presChanged || gc.isPublic) notifyBucket(jobId);
      else notifyUser(uid);

      return sendJson(res, 200, {
        ok: true,
        gc: { code: gc.code, name: gc.name, memberCount: gc.members.size, isPublic: gc.isPublic, ownerId: gc.ownerId },
      });
    }

    if (req.method === "POST" && path === "/gc/join") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const code = cleanStr(String(body.code || ""), 16).toUpperCase();
      const gc = groupChats.get(code);
      if (!gc || gc.jobId !== jobId) {
        return sendJson(res, 404, { ok: false, error: "GC not found in this server" });
      }
      if (!checkRateLimit("gc_join", uid, 30000, 10)) {
        return sendJson(res, 429, { ok: false, error: "Slow down!" });
      }

      const invMap = pendingInvites.get(uid);
      if (invMap && invMap.delete(code)) inviteSeq++;

      touchPresence(uid, sess.username, sess.displayName, body.placeId, jobId, sess.isAdmin);

      const already = gc.members.has(uid);
      gc.members.add(uid);
      gc.lastActive = Date.now();
      addUserIndex(userGcIndex, uid, code);

      const bucket = getBucket(jobId);
      bucket.gcVersion++;
      if (gc.isPublic) rebuildPublicGcsCache(jobId, bucket);
      scheduleSave();

      if (!already) {
        pushMessage(`gc:${code}`, {
          channelType: "gc",
          channelId: code,
          jobId,
          userId: "0",
          username: "System",
          displayName: "System",
          text: `${sess.displayName} joined the GC`,
          isSystem: true,
        });
      }

      if (gc.isPublic) notifyBucket(jobId);
      else notifyGc(gc);

      return sendJson(res, 200, {
        ok: true,
        gc: { code: gc.code, name: gc.name, memberCount: gc.members.size, isPublic: gc.isPublic, ownerId: gc.ownerId },
      });
    }

    if (req.method === "POST" && path === "/gc/leave") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const code = cleanStr(String(body.code || ""), 16).toUpperCase();
      const gc = groupChats.get(code);
      if (!gc || gc.jobId !== jobId) return sendJson(res, 404, { ok: false, error: "GC not found" });

      gc.members.delete(uid);
      removeUserIndex(userGcIndex, uid, code);
      gc.lastActive = Date.now();

      const bucket = getBucket(jobId);
      bucket.gcVersion++;

      if (gc.members.size === 0) {
        groupChats.delete(code);
        channels.delete(`gc:${code}`);
        pinnedByChannel.delete(`gc:${code}`);
      } else {
        if (gc.ownerId === uid) gc.ownerId = gc.members.values().next().value;
        pushMessage(`gc:${code}`, {
          channelType: "gc",
          channelId: code,
          jobId,
          userId: "0",
          username: "System",
          displayName: "System",
          text: `${sess.displayName} left the GC`,
          isSystem: true,
        });
      }
      if (gc.isPublic) rebuildPublicGcsCache(jobId, bucket);
      scheduleSave();

      if (gc.isPublic) notifyBucket(jobId);
      else {
        notifyGc(gc);
        notifyUser(uid);
      }
      return sendJson(res, 200, { ok: true });
    }

    if (req.method === "POST" && path === "/gc/invite") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const code = cleanStr(String(body.code || ""), 16).toUpperCase();
      const targetUid = cleanStr(String(body.targetUserId || ""), 32);
      const gc = groupChats.get(code);
      if (!gc || gc.jobId !== jobId) return sendJson(res, 404, { ok: false, error: "GC not found" });
      if (!gc.members.has(uid)) return sendJson(res, 403, { ok: false, error: "Not a member" });
      if (!targetUid || gc.members.has(targetUid)) {
        return sendJson(res, 400, { ok: false, error: "User already in GC" });
      }
      if (!checkRateLimit("gc_invite", uid, 20000, 8)) {
        return sendJson(res, 429, { ok: false, error: "Slow down!" });
      }

      let invMap = pendingInvites.get(targetUid);
      if (!invMap) {
        invMap = new Map();
        pendingInvites.set(targetUid, invMap);
      }
      invMap.set(code, {
        code: gc.code,
        name: gc.name,
        jobId,
        fromUserId: uid,
        fromName: sess.displayName,
        ts: Date.now(),
      });
      inviteSeq++;
      notifyUser(targetUid);
      return sendJson(res, 200, { ok: true });
    }

    if (req.method === "POST" && path === "/gc/decline") {
      const body = await readJsonBody(req);
      const code = cleanStr(String(body.code || ""), 16).toUpperCase();
      const invMap = pendingInvites.get(uid);
      if (invMap && invMap.delete(code)) {
        inviteSeq++;
        notifyUser(uid);
      }
      return sendJson(res, 200, { ok: true });
    }

    if (req.method === "POST" && path === "/gc/kick") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const code = cleanStr(String(body.code || ""), 16).toUpperCase();
      const targetUid = cleanStr(String(body.targetUserId || ""), 32);
      const gc = groupChats.get(code);
      if (!gc || gc.jobId !== jobId) return sendJson(res, 404, { ok: false, error: "GC not found" });
      if (gc.ownerId !== uid && !sess.isAdmin) return sendJson(res, 403, { ok: false, error: "Owner only" });
      if (!targetUid || targetUid === gc.ownerId || !gc.members.has(targetUid)) {
        return sendJson(res, 400, { ok: false, error: "Cannot kick user" });
      }

      gc.members.delete(targetUid);
      removeUserIndex(userGcIndex, targetUid, code);
      const bucket = getBucket(jobId);
      bucket.gcVersion++;
      if (gc.isPublic) rebuildPublicGcsCache(jobId, bucket);
      scheduleSave();

      const uInfo = bucket.users.get(targetUid);
      const targetName = uInfo ? uInfo.displayName : targetUid;
      if (sess.isAdmin) addModLog(sess, "GC_KICK", targetName, `Kicked from GC ${code}`);
      pushMessage(`gc:${code}`, {
        channelType: "gc",
        channelId: code,
        jobId,
        userId: "0",
        username: "System",
        displayName: "System",
        text: `${targetName} was kicked from the GC`,
        isSystem: true,
      });

      notifyGc(gc);
      notifyUser(targetUid);
      return sendJson(res, 200, { ok: true });
    }

    if (req.method === "POST" && path === "/react") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const channelType = cleanStr(body.channelType, 16);
      const msgId = Number(body.msgId || 0);
      const emoji = cleanStr(body.emoji, 8);
      if (!msgId || !ALLOWED_REACTIONS.has(emoji)) {
        return sendJson(res, 400, { ok: false, error: "Invalid reaction" });
      }
      if (!checkRateLimit("react", uid, 5000, 10)) {
        return sendJson(res, 429, { ok: false, error: "Slow down!" });
      }

      let chKey = "";
      let channelId = "";
      let gcRef = null;
      let targetUid = null;
      if (channelType === "server") {
        channelId = jobId;
        chKey = `server:${jobId}`;
      } else if (channelType === "gc") {
        channelId = cleanStr(String(body.channelId || ""), 16).toUpperCase();
        gcRef = groupChats.get(channelId);
        if (!gcRef || gcRef.jobId !== jobId || !gcRef.members.has(uid)) {
          return sendJson(res, 403, { ok: false, error: "Forbidden" });
        }
        chKey = `gc:${channelId}`;
      } else if (channelType === "dm") {
        targetUid = cleanStr(String(body.targetUserId || ""), 32);
        if (!targetUid) return sendJson(res, 400, { ok: false, error: "Missing targetUserId" });
        chKey = dmChannelKey(jobId, uid, targetUid);
        channelId = chKey;
      } else {
        return sendJson(res, 400, { ok: false, error: "Invalid channelType" });
      }

      const m = findMessageById(chKey, msgId);
      if (!m || m.deleted) return sendJson(res, 404, { ok: false, error: "Message not found" });

      let rSet = m._reactMap.get(emoji);
      if (!rSet) {
        rSet = new Set();
        m._reactMap.set(emoji, rSet);
      }
      if (rSet.has(uid)) rSet.delete(uid);
      else rSet.add(uid);

      const reactions = serializeReactions(m._reactMap) || {};
      pushUpdate({
        type: "react",
        jobId,
        channelKey: chKey,
        channelType,
        channelId,
        msgId,
        reactions,
      });

      if (channelType === "server") notifyBucket(jobId);
      else if (channelType === "gc" && gcRef) notifyGc(gcRef);
      else if (channelType === "dm") {
        notifyUser(uid);
        notifyUser(targetUid);
      }

      return sendJson(res, 200, { ok: true, reactions });
    }

    if (req.method === "POST" && path === "/edit") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const channelType = cleanStr(body.channelType, 16);
      const msgId = Number(body.msgId || 0);
      let newText = cleanStr(body.text, MAX_MSG_LEN);
      if (!msgId || !newText) return sendJson(res, 400, { ok: false, error: "Missing text" });

      if (!sess.isAdmin && channelType === "server" && lockedServers.has(jobId)) {
        return sendJson(res, 403, { ok: false, error: "Server chat is locked down by an Admin" });
      }
      const linksBlocked = linkFilterByServer.get(jobId) !== false;
      if (!sess.isAdmin && linksBlocked && LINK_REGEX.test(newText)) {
        return sendJson(res, 400, { ok: false, error: "Links are blocked here" });
      }
      if (!sess.isAdmin) newText = applyWordFilter(newText);

      let chKey = "";
      let channelId = "";
      let gcRef = null;
      let targetUid = null;
      if (channelType === "server") {
        channelId = jobId;
        chKey = `server:${jobId}`;
      } else if (channelType === "gc") {
        channelId = cleanStr(String(body.channelId || ""), 16).toUpperCase();
        gcRef = groupChats.get(channelId);
        if (!gcRef || gcRef.jobId !== jobId) return sendJson(res, 404, { ok: false });
        chKey = `gc:${channelId}`;
      } else if (channelType === "dm") {
        targetUid = cleanStr(String(body.targetUserId || ""), 32);
        chKey = dmChannelKey(jobId, uid, targetUid);
        channelId = chKey;
      } else {
        return sendJson(res, 400, { ok: false });
      }

      const m = findMessageById(chKey, msgId);
      if (!m || m.deleted) return sendJson(res, 404, { ok: false, error: "Message not found" });
      if (m.userId !== uid) return sendJson(res, 403, { ok: false, error: "Can only edit your own message" });

      m.text = newText;
      m.edited = true;
      pushUpdate({
        type: "edit",
        jobId,
        channelKey: chKey,
        channelType,
        channelId,
        msgId,
        text: newText,
      });

      if (channelType === "server") notifyBucket(jobId);
      else if (channelType === "gc" && gcRef) notifyGc(gcRef);
      else if (channelType === "dm") {
        notifyUser(uid);
        notifyUser(targetUid);
      }

      return sendJson(res, 200, { ok: true });
    }

    if (req.method === "POST" && path === "/delete") {
      const body = await readJsonBody(req);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const channelType = cleanStr(body.channelType, 16);
      const msgId = Number(body.msgId || 0);
      if (!msgId) return sendJson(res, 400, { ok: false });

      let chKey = "";
      let channelId = "";
      let gcRef = null;
      let targetUid = null;
      if (channelType === "server") {
        channelId = jobId;
        chKey = `server:${jobId}`;
      } else if (channelType === "gc") {
        channelId = cleanStr(String(body.channelId || ""), 16).toUpperCase();
        gcRef = groupChats.get(channelId);
        if (!gcRef || gcRef.jobId !== jobId) return sendJson(res, 404, { ok: false });
        chKey = `gc:${channelId}`;
      } else if (channelType === "dm") {
        targetUid = cleanStr(String(body.targetUserId || ""), 32);
        chKey = dmChannelKey(jobId, uid, targetUid);
        channelId = chKey;
      } else {
        return sendJson(res, 400, { ok: false });
      }

      const m = findMessageById(chKey, msgId);
      if (!m) return sendJson(res, 404, { ok: false, error: "Message not found" });
      if (m.userId !== uid && !sess.isAdmin) {
        return sendJson(res, 403, { ok: false, error: "Can only delete your own message" });
      }

      m.deleted = true;
      m.text = "[deleted]";
      m.replyTo = null;
      m.spot = null;
      m.sticker = null;
      m.poll = null;
      m._reactMap.clear();
      pushUpdate({
        type: "delete",
        jobId,
        channelKey: chKey,
        channelType,
        channelId,
        msgId,
      });

      if (channelType === "server") notifyBucket(jobId);
      else if (channelType === "gc" && gcRef) notifyGc(gcRef);
      else if (channelType === "dm") {
        notifyUser(uid);
        notifyUser(targetUid);
      }

      return sendJson(res, 200, { ok: true });
    }

    if (req.method === "POST" && path === "/send") {
      const body = await readJsonBody(req);
      const channelType = cleanStr(body.channelType, 16);
      const jobId = cleanStr(String(body.jobId || sess.jobId || "default"), 64);
      const rawText = cleanStr(body.text, MAX_MSG_LEN);

      let sticker = null;
      if (body.sticker && typeof body.sticker === "object") {
        const aid = cleanStr(String(body.sticker.assetId || ""), 20);
        if (/^\d{4,18}$/.test(aid)) {
          sticker = { assetId: aid, label: cleanStr(String(body.sticker.label || ""), 24) };
        }
      }

      let text = rawText || (sticker ? (sticker.label ? `[Sticker: ${sticker.label}]` : "[Sticker]") : "");
      if (!text) return sendJson(res, 400, { ok: false, error: "Empty message" });

      const muteInfo = mutedUsers.get(uid);
      if (muteInfo) {
        if (muteInfo.until === 0 || muteInfo.until > Date.now()) {
          const minsLeft = muteInfo.until > 0
            ? Math.ceil((muteInfo.until - Date.now()) / 60000) + "m"
            : "indefinitely";
          return sendJson(res, 403, { ok: false, error: `You are muted (${minsLeft})` });
        }
        mutedUsers.delete(uid);
      }

      if (sess.isAdmin && text.startsWith("/")) {
        const parts = text.split(/\s+/);
        const cmd = parts[0].toLowerCase();

        if (cmd === "/announce") {
          const annText = text.slice(cmd.length).trim();
          if (!annText) return sendJson(res, 400, { ok: false, error: "Usage: /announce <message>" });
          const msg = pushMessage(`server:${jobId}`, {
            channelType: "server",
            channelId: jobId,
            jobId,
            userId: uid,
            username: sess.username,
            displayName: sess.displayName,
            groupRole: sess.groupRole || "Member",
            isAdmin: true,
            isAnnounce: true,
            text: annText,
            isSystem: false,
          });
          notifyBucket(jobId);
          return sendJson(res, 200, { ok: true, message: serializeMessage(msg) });
        }

        if (cmd === "/lock" || cmd === "/unlock") {
          const arg = (parts[1] || "").toLowerCase();
          const shouldLock = cmd === "/lock" ? arg !== "off" : false;
          if (shouldLock) lockedServers.add(jobId);
          else lockedServers.delete(jobId);
          addModLog(sess, shouldLock ? "LOCK" : "UNLOCK", jobId, shouldLock ? "Locked server chat" : "Unlocked server chat");
          const bucket = getBucket(jobId);
          bucket.version++;
          scheduleSave();
          const sys = pushMessage(`server:${jobId}`, {
            channelType: "server",
            channelId: jobId,
            jobId,
            userId: "0",
            username: "System",
            displayName: "System",
            text: shouldLock ? `🔒 Server chat locked down by ${sess.displayName}` : `🔓 Server chat unlocked by ${sess.displayName}`,
            isSystem: true,
          });
          notifyBucket(jobId);
          return sendJson(res, 200, { ok: true, locked: shouldLock, message: serializeMessage(sys) });
        }

        if (cmd === "/filter") {
          const sub = (parts[1] || "").toLowerCase();
          if (sub === "add" && parts[2]) {
            const w = cleanStr(parts.slice(2).join(" "), 32).toLowerCase();
            if (w.length < 2) return sendJson(res, 400, { ok: false, error: "Word too short" });
            blockedWords.add(w);
            addModLog(sess, "FILTER_ADD", w, "Added blocked word");
            scheduleSave();
            return sendJson(res, 200, { ok: true, notice: `Added "${w}" to bad-word filter` });
          }
          if ((sub === "remove" || sub === "del") && parts[2]) {
            const w = cleanStr(parts.slice(2).join(" "), 32).toLowerCase();
            blockedWords.delete(w);
            addModLog(sess, "FILTER_REMOVE", w, "Removed blocked word");
            scheduleSave();
            return sendJson(res, 200, { ok: true, notice: `Removed "${w}" from bad-word filter` });
          }
          if (sub === "on" || sub === "off") {
            filterEnabled = sub === "on";
            addModLog(sess, "FILTER_TOGGLE", filterEnabled ? "ON" : "OFF", `Filter turned ${sub}`);
            scheduleSave();
            return sendJson(res, 200, { ok: true, notice: `Bad-word filter ${filterEnabled ? "enabled" : "disabled"}` });
          }
          if (sub === "list") {
            const words = Array.from(blockedWords);
            return sendJson(res, 200, {
              ok: true,
              notice: `Filter ${filterEnabled ? "ON" : "OFF"} (${words.length}): ${words.join(", ") || "none"}`,
            });
          }
          return sendJson(res, 400, { ok: false, error: "Usage: /filter add|remove|list|on|off [word]" });
        }

        if (cmd === "/slowmode") {
          const sec = Math.max(0, Math.min(120, Number(parts[1] || 0)));
          const chKey = channelType === "gc"
            ? `gc:${cleanStr(String(body.channelId || ""), 16).toUpperCase()}`
            : `server:${jobId}`;
          if (sec === 0) slowmodeByChannel.delete(chKey);
          else slowmodeByChannel.set(chKey, sec);
          addModLog(sess, "SLOWMODE", chKey, `${sec}s`);
          scheduleSave();
          const sys = pushMessage(chKey, {
            channelType: channelType === "gc" ? "gc" : "server",
            channelId: chKey.startsWith("gc:") ? chKey.slice(3) : jobId,
            jobId,
            userId: "0",
            username: "System",
            displayName: "System",
            text: sec === 0 ? "Slowmode disabled" : `Slowmode set to ${sec}s by ${sess.displayName}`,
            isSystem: true,
          });
          if (chKey.startsWith("gc:")) {
            const gc = groupChats.get(chKey.slice(3));
            if (gc) notifyGc(gc);
          } else {
            notifyBucket(jobId);
          }
          return sendJson(res, 200, { ok: true, message: serializeMessage(sys) });
        }

        if (cmd === "/links") {
          const mode = (parts[1] || "").toLowerCase();
          const block = mode !== "on";
          linkFilterByServer.set(jobId, block);
          addModLog(sess, "LINKS", jobId, block ? "Links blocked" : "Links allowed");
          scheduleSave();
          const sys = pushMessage(`server:${jobId}`, {
            channelType: "server",
            channelId: jobId,
            jobId,
            userId: "0",
            username: "System",
            displayName: "System",
            text: block ? "Link blocker enabled" : "Links allowed by Admin",
            isSystem: true,
          });
          notifyBucket(jobId);
          return sendJson(res, 200, { ok: true, message: serializeMessage(sys) });
        }

        if (cmd === "/mute") {
          const targetArg = parts[1];
          const mins = Math.max(1, Math.min(1440, Number(parts[2] || 10)));
          const tUid = resolveUserByNameOrId(jobId, targetArg);
          if (!tUid || tUid === uid) return sendJson(res, 404, { ok: false, error: "User not found" });
          mutedUsers.set(tUid, { until: Date.now() + mins * 60000, by: sess.username });
          addModLog(sess, "MUTE", targetArg, `${mins}m (uid:${tUid})`);
          scheduleSave();
          const sys = pushMessage(`server:${jobId}`, {
            channelType: "server",
            channelId: jobId,
            jobId,
            userId: "0",
            username: "System",
            displayName: "System",
            text: `${targetArg} was muted for ${mins}m by ${sess.displayName}`,
            isSystem: true,
          });
          notifyBucket(jobId);
          return sendJson(res, 200, { ok: true, message: serializeMessage(sys) });
        }

        if (cmd === "/unmute") {
          const targetArg = parts[1];
          const tUid = resolveUserByNameOrId(jobId, targetArg);
          if (!tUid) return sendJson(res, 404, { ok: false, error: "User not found" });
          mutedUsers.delete(tUid);
          addModLog(sess, "UNMUTE", targetArg, `Unmuted (uid:${tUid})`);
          scheduleSave();
          const sys = pushMessage(`server:${jobId}`, {
            channelType: "server",
            channelId: jobId,
            jobId,
            userId: "0",
            username: "System",
            displayName: "System",
            text: `${targetArg} was unmuted by ${sess.displayName}`,
            isSystem: true,
          });
          notifyBucket(jobId);
          return sendJson(res, 200, { ok: true, message: serializeMessage(sys) });
        }

        if (cmd === "/ban") {
          const targetArg = parts[1];
          const tUid = resolveUserByNameOrId(jobId, targetArg);
          if (!tUid || tUid === uid || ADMIN_IDS.has(tUid)) {
            return sendJson(res, 400, { ok: false, error: "Cannot ban user" });
          }
          bannedUsers.add(tUid);
          addModLog(sess, "BAN", targetArg, `Banned (uid:${tUid})`);
          const tok = activeTokenByUser.get(tUid);
          if (tok) { sessionsByToken.delete(tok); activeTokenByUser.delete(tUid); }
          const bucket = serverBuckets.get(jobId);
          if (bucket && bucket.users.delete(tUid)) {
            bucket.version++;
            rebuildUsersCache(bucket);
            rebuildGlobalUsersCache();
          }
          scheduleSave();
          const sys = pushMessage(`server:${jobId}`, {
            channelType: "server",
            channelId: jobId,
            jobId,
            userId: "0",
            username: "System",
            displayName: "System",
            text: `${targetArg} was banned from Valhalla Chat`,
            isSystem: true,
          });
          notifyBucket(jobId);
          notifyUser(tUid);
          return sendJson(res, 200, { ok: true, message: serializeMessage(sys) });
        }

        if (cmd === "/unban") {
          const targetArg = parts[1];
          const tUid = resolveUserByNameOrId(jobId, targetArg);
          if (!tUid) return sendJson(res, 404, { ok: false, error: "User not found" });
          bannedUsers.delete(tUid);
          addModLog(sess, "UNBAN", targetArg, `Unbanned (uid:${tUid})`);
          scheduleSave();
          return sendJson(res, 200, { ok: true, notice: `Unbanned ${targetArg}` });
        }
      }

      if (!sess.isAdmin && channelType === "server" && lockedServers.has(jobId)) {
        return sendJson(res, 403, { ok: false, error: "Server chat is locked down by an Admin" });
      }

      const linksBlocked = linkFilterByServer.get(jobId) !== false;
      if (!sess.isAdmin && linksBlocked && LINK_REGEX.test(text)) {
        return sendJson(res, 400, { ok: false, error: "Links are blocked here" });
      }

      if (!checkRateLimit("send", uid, 10000, 12)) {
        return sendJson(res, 429, { ok: false, error: "Slow down!" });
      }

      // Duplicate message anti-spam check
      if (!sess.isAdmin && !sticker) {
        const norm = text.toLowerCase().replace(/\s+/g, " ");
        const nowTs = Date.now();
        const prevSpam = lastSpamByUser.get(uid);
        if (prevSpam && prevSpam.lastNorm === norm && nowTs - prevSpam.lastTs < 8000) {
          prevSpam.repeatCount++;
          prevSpam.lastTs = nowTs;
          return sendJson(res, 429, { ok: false, error: "Duplicate spam blocked — wait a moment" });
        }
        lastSpamByUser.set(uid, { lastNorm: norm, lastTs: nowTs, repeatCount: 1 });
      }

      if (!sess.isAdmin) text = applyWordFilter(text);

      let poll = null;
      if (text.toLowerCase().startsWith("/poll ")) {
        poll = parsePollCommand(text);
        if (!poll) {
          return sendJson(res, 400, { ok: false, error: 'Usage: /poll "Question" "Opt1" "Opt2" ...' });
        }
        text = `📊 Poll: ${poll.question}`;
      }

      const presChanged = touchPresence(uid, sess.username, sess.displayName, body.placeId, jobId, sess.isAdmin, sess.groupRole);

      let replyTo = null;
      if (body.replyTo && typeof body.replyTo === "object") {
        const rName = cleanStr(String(body.replyTo.displayName || ""), 32);
        const rText = cleanStr(String(body.replyTo.text || ""), 80);
        if (rName && rText) {
          replyTo = { id: Number(body.replyTo.id || 0), displayName: rName, text: rText };
        }
      }

      let spot = null;
      if (body.spot && typeof body.spot === "object") {
        const x = Number(body.spot.x);
        const y = Number(body.spot.y);
        const z = Number(body.spot.z);
        if (Number.isFinite(x) && Number.isFinite(y) && Number.isFinite(z)) {
          spot = { x: Math.round(x * 10) / 10, y: Math.round(y * 10) / 10, z: Math.round(z * 10) / 10 };
        }
      }

      let channelKey = "";
      let channelId = cleanStr(String(body.channelId || ""), 80);
      let gcRef = null;
      let targetUid = null;

      if (channelType === "server") {
        channelId = jobId;
        channelKey = `server:${jobId}`;
      } else if (channelType === "gc") {
        channelId = channelId.toUpperCase();
        gcRef = groupChats.get(channelId);
        if (!gcRef || gcRef.jobId !== jobId || !gcRef.members.has(uid)) {
          return sendJson(res, 404, { ok: false, error: "GC not found or you were removed" });
        }
        gcRef.lastActive = Date.now();
        channelKey = `gc:${channelId}`;
      } else if (channelType === "dm") {
        targetUid = cleanStr(String(body.targetUserId || ""), 32);
        if (!targetUid) return sendJson(res, 400, { ok: false, error: "Missing targetUserId" });
        channelKey = dmChannelKey(jobId, uid, targetUid);
        channelId = channelKey;
        addUserIndex(userDmIndex, uid, channelKey);
        addUserIndex(userDmIndex, targetUid, channelKey);
      } else {
        return sendJson(res, 400, { ok: false, error: "Invalid channelType" });
      }

      // Per-channel slowmode enforcement
      const slowSec = slowmodeByChannel.get(channelKey) || 0;
      if (slowSec > 0 && !sess.isAdmin) {
        const smKey = `${uid}:${channelKey}`;
        const lastTs = lastSendByUserChannel.get(smKey) || 0;
        const diffSec = (Date.now() - lastTs) / 1000;
        if (diffSec < slowSec) {
          const left = Math.ceil(slowSec - diffSec);
          return sendJson(res, 429, { ok: false, error: `Slowmode: wait ${left}s` });
        }
        lastSendByUserChannel.set(smKey, Date.now());
      }

      const tMap = typingByChannel.get(channelKey);
      if (tMap && tMap.delete(uid)) typingSeq++;

      const msg = pushMessage(channelKey, {
        channelType,
        channelId,
        jobId,
        userId: uid,
        username: sess.username,
        displayName: sess.displayName,
        groupRole: sess.groupRole || "Member",
        isAdmin: sess.isAdmin,
        text,
        replyTo,
        spot,
        sticker,
        poll,
        isSystem: false,
      });

      if (presChanged) notifyAll();
      else if (channelType === "server") notifyBucket(jobId);
      else if (channelType === "gc" && gcRef) notifyGc(gcRef);
      else if (channelType === "dm") {
        notifyUser(uid);
        notifyUser(targetUid);
      }

      return sendJson(res, 200, { ok: true, message: serializeMessage(msg) });
    }

    if (req.method === "GET" && path === "/poll") {
      const jobId = cleanStr(url.searchParams.get("jobId") || sess.jobId || "default", 64);
      const placeId = cleanStr(url.searchParams.get("placeId") || "", 32);
      const reqBootId = cleanStr(url.searchParams.get("bootId") || "", 16);

      const rebooted = Boolean(reqBootId && reqBootId !== SERVER_BOOT_ID);
      const afterId = rebooted ? 0 : Number(url.searchParams.get("afterId") || 0);
      const clientPresVer = rebooted ? -1 : Number(url.searchParams.get("presVer") || -1);
      const clientGcVer = rebooted ? -1 : Number(url.searchParams.get("gcVer") || -1);
      const clientTypingSeq = rebooted ? -1 : Number(url.searchParams.get("typingSeq") || -1);
      const clientUpdateSeq = rebooted ? 0 : Number(url.searchParams.get("updateSeq") || 0);
      const clientInviteSeq = rebooted ? -1 : Number(url.searchParams.get("inviteSeq") || -1);
      const clientPinSeq = rebooted ? -1 : Number(url.searchParams.get("pinSeq") || -1);
      const clientGlobalVer = rebooted ? -1 : Number(url.searchParams.get("globalVer") || -1);
      const waitSec = Math.max(0, Math.min(MAX_POLL_WAIT_SEC, Number(url.searchParams.get("wait") || 0)));

      const presChanged = touchPresence(uid, sess.username, sess.displayName, placeId, jobId, sess.isAdmin, sess.groupRole);
      if (presChanged) notifyAll();

      const immediate = collectDelta(
        uid, jobId, afterId, clientPresVer, clientGcVer, clientTypingSeq, clientUpdateSeq, clientInviteSeq, clientPinSeq, clientGlobalVer
      );
      if (immediate || waitSec <= 0) {
        const bucket = getBucket(jobId);
        return sendJson(res, 200, immediate || {
          ok: true,
          bootId: SERVER_BOOT_ID,
          latestId: nextMsgId,
          presVer: bucket.version,
          gcVer: bucket.gcVersion,
          typingSeq,
          updateSeq,
          inviteSeq,
          pinSeq,
          globalPresVer: globalPresVersion,
          locked: lockedServers.has(jobId),
        });
      }

      let finished = false;
      let timer = null;
      let set = waitersByUser.get(uid);
      if (!set) {
        set = new Set();
        waitersByUser.set(uid, set);
      }

      const cleanup = () => {
        if (timer) { clearTimeout(timer); timer = null; }
        const s = waitersByUser.get(uid);
        if (s) {
          s.delete(onWake);
          if (s.size === 0) waitersByUser.delete(uid);
        }
      };

      const onWake = () => {
        if (finished) return;
        if (bannedUsers.has(uid)) {
          finished = true;
          cleanup();
          sendJson(res, 403, { ok: false, error: "Banned" });
          return;
        }
        const delta = collectDelta(
          uid, jobId, afterId, clientPresVer, clientGcVer, clientTypingSeq, clientUpdateSeq, clientInviteSeq, clientPinSeq, clientGlobalVer
        );
        if (!delta) return;
        finished = true;
        cleanup();
        sendJson(res, 200, delta);
      };

      set.add(onWake);

      timer = setTimeout(() => {
        if (finished) return;
        finished = true;
        cleanup();
        const bucket = getBucket(jobId);
        sendJson(res, 200, {
          ok: true,
          bootId: SERVER_BOOT_ID,
          latestId: nextMsgId,
          presVer: bucket.version,
          gcVer: bucket.gcVersion,
          typingSeq,
          updateSeq,
          inviteSeq,
          pinSeq,
          globalPresVer: globalPresVersion,
          locked: lockedServers.has(jobId),
        });
      }, waitSec * 1000);

      req.on("close", () => {
        if (finished) return;
        finished = true;
        cleanup();
      });
      return;
    }

    return sendJson(res, 404, { ok: false, error: "Not found" });
  } catch (err) {
    return sendJson(res, 500, { ok: false, error: err.message || "Server error" });
  }
});

loadPersistentState().finally(() => {
  server.listen(PORT, () => {
    console.log(`[Valhalla Chat Relay V5] Boot ${SERVER_BOOT_ID} listening on http://localhost:${PORT}`);
  });
});

function shutdown() {
  server.close(() => process.exit(0));
  setTimeout(() => process.exit(0), 2000).unref();
}
process.on("SIGTERM", shutdown);
process.on("SIGINT", shutdown);
