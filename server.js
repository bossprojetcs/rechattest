/**
 * Valhalla Chat Relay Server V2 (Zero dependencies — Node.js >= 18)
 * High-Traffic Edition:
 *   • O(1) per-user & per-server channel indexing (no full scans)
 *   • HTTP Long-Polling (real-time delivery + ~12x less bandwidth)
 *   • Cached presence & GC lists with version deltas
 *   • Strictly in-server (JobId isolated), Group Chats, Private DMs
 *   • Replies, typing indicators, bootId resync, rate limits & auto-pruning
 *
 * Run locally:
 *   node server.js
 *
 * Optional env vars:
 *   PORT=3000
 *   RELAY_KEY=your-optional-secret
 */

const http = require("node:http");
const crypto = require("node:crypto");
const { URL } = require("node:url");

const PORT = Number(process.env.PORT || 3000);
const RELAY_KEY = process.env.RELAY_KEY || "";
const SERVER_BOOT_ID = crypto.randomBytes(4).toString("hex");

const MAX_BODY_BYTES = 16 * 1024;
const MAX_MSG_LEN = 350;
const MAX_CHANNEL_MSGS = 100;
const PRESENCE_TTL_MS = 35 * 1000;
const CHANNEL_IDLE_TTL_MS = 6 * 60 * 60 * 1000;
const TYPING_TTL_MS = 3500;
const MAX_POLL_WAIT_SEC = 15;

let nextMsgId = 0;
let typingSeq = 0;

/**
 * Per channel message ring buffers + last activity timestamp
 * @type {Map<string, { msgs: Array<object>, lastActive: number }>}
 */
const channels = new Map();

/**
 * Per user DM channel index: uid -> Set<dmChannelKey>
 * @type {Map<string, Set<string>>}
 */
const userDmIndex = new Map();

/**
 * Per user GC code index: uid -> Set<gcCode>
 * @type {Map<string, Set<string>>}
 */
const userGcIndex = new Map();

/**
 * Group chats by code
 * @type {Map<string, { code: string, name: string, ownerId: string, jobId: string, isPublic: boolean, members: Set<string>, createdAt: number, lastActive: number }>}
 */
const groupChats = new Map();

/**
 * Per Roblox server (jobId) presence & cached snapshot
 * @type {Map<string, { users: Map<string, { userId: string, username: string, displayName: string, placeId: string, lastSeen: number }>, version: number, cachedUsers: Array<object>, gcVersion: number, cachedPublicGcs: Array<object> }>}
 */
const serverBuckets = new Map();

/**
 * Active typing indicators: channelKey -> Map<uid, { userId: string, displayName: string, expiresAt: number }>
 * @type {Map<string, Map<string, { userId: string, displayName: string, expiresAt: number }>>}
 */
const typingByChannel = new Map();

/**
 * Long-poll waiters: uid -> Set<() => void>
 * @type {Map<string, Set<Function>>}
 */
const waitersByUser = new Map();

/**
 * Rate limit buckets: "action:uid" -> Array<number>
 * @type {Map<string, Array<number>>}
 */
const rateLimits = new Map();

function sendJson(res, status, data) {
  if (res.writableEnded) return;
  const body = JSON.stringify(data);
  res.writeHead(status, {
    "Content-Type": "application/json; charset=utf-8",
    "Access-Control-Allow-Origin": "*",
    "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
    "Access-Control-Allow-Headers": "Content-Type, X-Valhalla-Key",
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
    });
  }
  list.sort((a, b) => a.displayName.localeCompare(b.displayName));
  bucket.cachedUsers = list;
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
      });
    }
  }
  list.sort((a, b) => a.name.localeCompare(b.name));
  bucket.cachedPublicGcs = list;
}

function touchPresence(uid, username, displayName, placeId, jobId) {
  if (!uid || !jobId) return false;
  const bucket = getBucket(jobId);
  const prev = bucket.users.get(uid);
  const cleanUser = cleanStr(username, 32) || (prev && prev.username) || `User_${uid}`;
  const cleanDisp = cleanStr(displayName, 32) || (prev && prev.displayName) || cleanUser;
  const now = Date.now();

  if (!prev) {
    bucket.users.set(uid, {
      userId: uid,
      username: cleanUser,
      displayName: cleanDisp,
      placeId: String(placeId || ""),
      lastSeen: now,
    });
    bucket.version++;
    rebuildUsersCache(bucket);
    return true;
  }

  prev.lastSeen = now;
  if (prev.username !== cleanUser || prev.displayName !== cleanDisp) {
    prev.username = cleanUser;
    prev.displayName = cleanDisp;
    bucket.version++;
    rebuildUsersCache(bucket);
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

function pushMessage(channelKey, msg) {
  let ch = channels.get(channelKey);
  if (!ch) {
    ch = { msgs: [], lastActive: Date.now() };
    channels.set(channelKey, ch);
  }
  const entry = {
    id: ++nextMsgId,
    ts: Date.now(),
    ...msg,
  };
  ch.msgs.push(entry);
  ch.lastActive = entry.ts;
  if (ch.msgs.length > MAX_CHANNEL_MSGS) {
    ch.msgs.splice(0, ch.msgs.length - MAX_CHANNEL_MSGS);
  }
  return entry;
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

function notifyGc(gc) {
  for (const uid of gc.members) notifyUser(uid);
}

function collectDelta(uid, jobId, afterId, clientPresVer, clientGcVer, clientTypingSeq) {
  const bucket = getBucket(jobId);
  const newMessages = [];

  // 1) Server channel (O(1))
  const srvCh = channels.get(`server:${jobId}`);
  if (srvCh) {
    for (const m of srvCh.msgs) {
      if (m.id > afterId) newMessages.push(m);
    }
  }

  // 2) Joined GCs for this user & jobId (O(user GCs))
  const myGcCodes = userGcIndex.get(uid);
  const myGcs = [];
  if (myGcCodes) {
    for (const code of myGcCodes) {
      const gc = groupChats.get(code);
      if (!gc || gc.jobId !== jobId) continue;
      myGcs.push({
        code: gc.code,
        name: gc.name,
        memberCount: gc.members.size,
        isPublic: gc.isPublic,
        ownerId: gc.ownerId,
      });
      const gcCh = channels.get(`gc:${code}`);
      if (gcCh) {
        for (const m of gcCh.msgs) {
          if (m.id > afterId) newMessages.push(m);
        }
      }
    }
  }

  // 3) DMs for this user & jobId (O(user DMs))
  const myDms = userDmIndex.get(uid);
  if (myDms) {
    const prefix = `dm:${jobId}:`;
    for (const dKey of myDms) {
      if (!dKey.startsWith(prefix)) continue;
      const dmCh = channels.get(dKey);
      if (dmCh) {
        for (const m of dmCh.msgs) {
          if (m.id > afterId) newMessages.push(m);
        }
      }
    }
  }

  if (newMessages.length > 1) {
    newMessages.sort((a, b) => a.id - b.id);
  }

  // 4) Active typing indicators relevant to this user
  const now = Date.now();
  const typing = {};
  const srvTyping = typingByChannel.get(`server:${jobId}`);
  if (srvTyping) {
    const names = [];
    for (const [tUid, info] of srvTyping.entries()) {
      if (info.expiresAt <= now) { srvTyping.delete(tUid); continue; }
      if (tUid !== uid) names.push(info.displayName);
    }
    if (names.length > 0) typing[`server:${jobId}`] = names;
  }
  if (myGcCodes) {
    for (const code of myGcCodes) {
      const gcTyping = typingByChannel.get(`gc:${code}`);
      if (!gcTyping) continue;
      const names = [];
      for (const [tUid, info] of gcTyping.entries()) {
        if (info.expiresAt <= now) { gcTyping.delete(tUid); continue; }
        if (tUid !== uid) names.push(info.displayName);
      }
      if (names.length > 0) typing[`gc:${code}`] = names;
    }
  }
  if (myDms) {
    const prefix = `dm:${jobId}:`;
    for (const dKey of myDms) {
      if (!dKey.startsWith(prefix)) continue;
      const dmTyping = typingByChannel.get(dKey);
      if (!dmTyping) continue;
      const names = [];
      for (const [tUid, info] of dmTyping.entries()) {
        if (info.expiresAt <= now) { dmTyping.delete(tUid); continue; }
        if (tUid !== uid) names.push(info.displayName);
      }
      if (names.length > 0) typing[dKey] = names;
    }
  }

  const presChanged = clientPresVer !== bucket.version;
  const gcChanged = clientGcVer !== bucket.gcVersion;
  const typChanged = clientTypingSeq !== typingSeq;

  if (newMessages.length === 0 && !presChanged && !gcChanged && !typChanged) {
    return null;
  }

  const out = {
    ok: true,
    bootId: SERVER_BOOT_ID,
    latestId: nextMsgId,
    presVer: bucket.version,
    gcVer: bucket.gcVersion,
    typingSeq,
  };
  if (newMessages.length > 0) out.messages = newMessages;
  if (presChanged) out.onlineUsers = bucket.cachedUsers;
  if (gcChanged) {
    out.myGcs = myGcs;
    out.publicGcs = bucket.cachedPublicGcs;
  }
  if (typChanged) out.typing = typing;
  return out;
}

// Background cleanup: offline presence, expired typing, idle channels/GCs
setInterval(() => {
  const now = Date.now();

  for (const [jobId, bucket] of serverBuckets.entries()) {
    let removed = false;
    for (const [uid, u] of bucket.users.entries()) {
      if (now - u.lastSeen > PRESENCE_TTL_MS) {
        bucket.users.delete(uid);
        removed = true;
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

  for (const [code, gc] of groupChats.entries()) {
    if (now - gc.lastActive > CHANNEL_IDLE_TTL_MS) {
      for (const uid of gc.members) removeUserIndex(userGcIndex, uid, code);
      groupChats.delete(code);
      channels.delete(`gc:${code}`);
      const bucket = serverBuckets.get(gc.jobId);
      if (bucket) {
        bucket.gcVersion++;
        rebuildPublicGcsCache(gc.jobId, bucket);
      }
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
}, 15 * 1000).unref();

const server = http.createServer(async (req, res) => {
  if (req.method === "OPTIONS") {
    res.writeHead(204, {
      "Access-Control-Allow-Origin": "*",
      "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
      "Access-Control-Allow-Headers": "Content-Type, X-Valhalla-Key",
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
        service: "Valhalla Chat Relay V2",
        bootId: SERVER_BOOT_ID,
        onlineUsers: totalUsers,
        activeServers: serverBuckets.size,
        groupChats: groupChats.size,
        latestId: nextMsgId,
      });
    }

    if (req.method === "POST" && path === "/typing") {
      const body = await readJsonBody(req);
      const uid = cleanStr(String(body.userId || ""), 32);
      const jobId = cleanStr(String(body.jobId || "default"), 64);
      const channelType = cleanStr(body.channelType, 16);
      const displayName = cleanStr(body.displayName || body.username, 32) || uid;
      if (!uid || !channelType) return sendJson(res, 400, { ok: false, error: "Missing fields" });
      if (!checkRateLimit("typing", uid, 1200, 2)) return sendJson(res, 200, { ok: true });

      let chKey = "";
      if (channelType === "server") {
        chKey = `server:${jobId}`;
      } else if (channelType === "gc") {
        const code = cleanStr(String(body.channelId || ""), 16).toUpperCase();
        const gc = groupChats.get(code);
        if (!gc || gc.jobId !== jobId) return sendJson(res, 404, { ok: false });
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
      tMap.set(uid, { userId: uid, displayName, expiresAt: Date.now() + TYPING_TTL_MS });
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
      const uid = cleanStr(String(body.userId || ""), 32);
      const jobId = cleanStr(String(body.jobId || "default"), 64);
      const name = cleanStr(body.name, 32);
      if (!uid || !name) return sendJson(res, 400, { ok: false, error: "Missing userId or GC name" });
      if (!checkRateLimit("gc_create", uid, 60000, 4)) {
        return sendJson(res, 429, { ok: false, error: "Too many GCs created, wait a moment" });
      }

      const presChanged = touchPresence(uid, body.username, body.displayName, body.placeId, jobId);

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

      const disp = cleanStr(body.displayName || body.username, 32) || uid;
      pushMessage(`gc:${code}`, {
        channelType: "gc",
        channelId: code,
        jobId,
        userId: "0",
        username: "System",
        displayName: "System",
        text: `${disp} created GC "${name}" (Code: ${code})`,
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
      const uid = cleanStr(String(body.userId || ""), 32);
      const jobId = cleanStr(String(body.jobId || "default"), 64);
      const code = cleanStr(String(body.code || ""), 16).toUpperCase();
      const gc = groupChats.get(code);
      if (!uid || !gc || gc.jobId !== jobId) {
        return sendJson(res, 404, { ok: false, error: "GC not found in this server" });
      }
      if (!checkRateLimit("gc_join", uid, 30000, 10)) {
        return sendJson(res, 429, { ok: false, error: "Slow down!" });
      }

      touchPresence(uid, body.username, body.displayName, body.placeId, jobId);

      const already = gc.members.has(uid);
      gc.members.add(uid);
      gc.lastActive = Date.now();
      addUserIndex(userGcIndex, uid, code);

      const bucket = getBucket(jobId);
      bucket.gcVersion++;
      if (gc.isPublic) rebuildPublicGcsCache(jobId, bucket);

      if (!already) {
        const disp = cleanStr(body.displayName || body.username, 32) || uid;
        pushMessage(`gc:${code}`, {
          channelType: "gc",
          channelId: code,
          jobId,
          userId: "0",
          username: "System",
          displayName: "System",
          text: `${disp} joined the GC`,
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
      const uid = cleanStr(String(body.userId || ""), 32);
      const jobId = cleanStr(String(body.jobId || "default"), 64);
      const code = cleanStr(String(body.code || ""), 16).toUpperCase();
      const gc = groupChats.get(code);
      if (!uid || !gc || gc.jobId !== jobId) {
        return sendJson(res, 404, { ok: false, error: "GC not found" });
      }

      gc.members.delete(uid);
      removeUserIndex(userGcIndex, uid, code);
      gc.lastActive = Date.now();

      const bucket = getBucket(jobId);
      bucket.gcVersion++;

      if (gc.members.size === 0) {
        groupChats.delete(code);
        channels.delete(`gc:${code}`);
      } else {
        const disp = cleanStr(body.displayName || body.username, 32) || uid;
        pushMessage(`gc:${code}`, {
          channelType: "gc",
          channelId: code,
          jobId,
          userId: "0",
          username: "System",
          displayName: "System",
          text: `${disp} left the GC`,
          isSystem: true,
        });
      }
      if (gc.isPublic) rebuildPublicGcsCache(jobId, bucket);

      if (gc.isPublic) notifyBucket(jobId);
      else {
        notifyGc(gc);
        notifyUser(uid);
      }

      return sendJson(res, 200, { ok: true });
    }

    if (req.method === "POST" && path === "/send") {
      const body = await readJsonBody(req);
      const uid = cleanStr(String(body.userId || ""), 32);
      const username = cleanStr(body.username, 32);
      const displayName = cleanStr(body.displayName || username, 32);
      const channelType = cleanStr(body.channelType, 16);
      const jobId = cleanStr(String(body.jobId || "default"), 64);
      const text = cleanStr(body.text, MAX_MSG_LEN);

      if (!uid || !username || !text) {
        return sendJson(res, 400, { ok: false, error: "Missing fields" });
      }
      if (!checkRateLimit("send", uid, 10000, 12)) {
        return sendJson(res, 429, { ok: false, error: "Slow down!" });
      }

      const presChanged = touchPresence(uid, username, displayName, body.placeId, jobId);

      let replyTo = null;
      if (body.replyTo && typeof body.replyTo === "object") {
        const rName = cleanStr(String(body.replyTo.displayName || ""), 32);
        const rText = cleanStr(String(body.replyTo.text || ""), 80);
        if (rName && rText) {
          replyTo = { id: Number(body.replyTo.id || 0), displayName: rName, text: rText };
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
        if (!gcRef || gcRef.jobId !== jobId) {
          return sendJson(res, 404, { ok: false, error: "GC not found in this server" });
        }
        if (!gcRef.members.has(uid)) {
          gcRef.members.add(uid);
          addUserIndex(userGcIndex, uid, channelId);
          const bucket = getBucket(jobId);
          bucket.gcVersion++;
          if (gcRef.isPublic) rebuildPublicGcsCache(jobId, bucket);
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

      // Clear sender's typing indicator on send
      const tMap = typingByChannel.get(channelKey);
      if (tMap && tMap.delete(uid)) typingSeq++;

      const msg = pushMessage(channelKey, {
        channelType,
        channelId,
        jobId,
        userId: uid,
        username,
        displayName,
        text,
        replyTo,
        isSystem: false,
      });

      if (presChanged || channelType === "server") {
        notifyBucket(jobId);
      } else if (channelType === "gc" && gcRef) {
        notifyGc(gcRef);
      } else if (channelType === "dm") {
        notifyUser(uid);
        notifyUser(targetUid);
      }

      return sendJson(res, 200, { ok: true, message: msg });
    }

    if (req.method === "GET" && path === "/poll") {
      const uid = cleanStr(url.searchParams.get("userId") || "", 32);
      const username = cleanStr(url.searchParams.get("username") || "", 32);
      const displayName = cleanStr(url.searchParams.get("displayName") || "", 32);
      const placeId = cleanStr(url.searchParams.get("placeId") || "", 32);
      const jobId = cleanStr(url.searchParams.get("jobId") || "default", 64);
      const reqBootId = cleanStr(url.searchParams.get("bootId") || "", 16);

      if (!uid) return sendJson(res, 400, { ok: false, error: "Missing userId" });

      const rebooted = Boolean(reqBootId && reqBootId !== SERVER_BOOT_ID);
      const afterId = rebooted ? 0 : Number(url.searchParams.get("afterId") || 0);
      const clientPresVer = rebooted ? -1 : Number(url.searchParams.get("presVer") || -1);
      const clientGcVer = rebooted ? -1 : Number(url.searchParams.get("gcVer") || -1);
      const clientTypingSeq = rebooted ? -1 : Number(url.searchParams.get("typingSeq") || -1);
      const waitSec = Math.max(0, Math.min(MAX_POLL_WAIT_SEC, Number(url.searchParams.get("wait") || 0)));

      const presChanged = touchPresence(uid, username, displayName, placeId, jobId);
      if (presChanged) notifyBucket(jobId);

      const immediate = collectDelta(uid, jobId, afterId, clientPresVer, clientGcVer, clientTypingSeq);
      if (immediate || waitSec <= 0) {
        const bucket = getBucket(jobId);
        return sendJson(res, 200, immediate || {
          ok: true,
          bootId: SERVER_BOOT_ID,
          latestId: nextMsgId,
          presVer: bucket.version,
          gcVer: bucket.gcVersion,
          typingSeq,
        });
      }

      // Long-poll: wait up to waitSec until a relevant change occurs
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
        const delta = collectDelta(uid, jobId, afterId, clientPresVer, clientGcVer, clientTypingSeq);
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

server.listen(PORT, () => {
  console.log(`[Valhalla Chat Relay V2] Boot ${SERVER_BOOT_ID} listening on http://localhost:${PORT}`);
});

function shutdown() {
  server.close(() => process.exit(0));
  setTimeout(() => process.exit(0), 2000).unref();
}
process.on("SIGTERM", shutdown);
process.on("SIGINT", shutdown);
