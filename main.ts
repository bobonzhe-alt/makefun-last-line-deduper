import { readdirSync, readFileSync, writeFileSync, mkdirSync } from "node:fs";

// Keep one copy of every different line: the copy at its last
// occurrence, in the order of those last places, byte-exact.
//
// The file is copied behind a sentinel LF, so buf[0] is a line end,
// the file occupies buf[1..n] and buf[n] is its final LF. Lines are
// walked from the end backwards: the first meeting of a line from
// the end is its last occurrence, so that copy is kept and every
// earlier copy is dropped. Kept lines are recorded as [start, end)
// pairs and finally compacted to the front of the buffer in runs,
// so the answer is one subarray written in one write.
//
// Line identity, cheapest first (the input holds no zero byte, and
// a line ends only at an LF, so every other byte is ordinary):
//   len 1-2:  a direct-address table on the packed bytes.
//   len 3-8:  an open-addressing table holding the exact packed
//             bytes (first four, last four, length); equality of
//             the slot is equality of the line.
//   len 9+:   the same table holding a 32-bit hash of every 4-byte
//             chunk of the line plus the kept copy's place. A hash
//             match is always confirmed by comparing every byte,
//             so lines that share a usual 32-bit hash, or the same
//             length and ends, are still told apart; collisions
//             can only cost time, never bytes.
//
// Files of mostly short lines are scanned byte by byte with the
// table work inline; files of longer lines first collect their
// line starts with a word-at-a-time scan. A short sample of the
// first lines estimates the average length and the line count,
// which also sizes the table.

function growTab(tab, cap) {
  const ncap = cap << 1;
  const ntab = new Int32Array(ncap * 3);
  const shift = 32 - (31 - Math.clz32(ncap));
  const tlen = ncap * 3;
  for (let i = 0; i < tab.length; i += 3) {
    const len = tab[i + 2];
    if (len !== 0) {
      const h = len <= 8 ? Math.imul(tab[i], 2654435761) ^ tab[i + 1] : tab[i];
      let idx = (h >>> shift) * 3;
      while (ntab[idx] !== 0) {
        idx += 3;
        if (idx >= tlen) idx -= tlen;
      }
      ntab[idx] = tab[i];
      ntab[idx + 1] = tab[i + 1];
      ntab[idx + 2] = len;
    }
  }
  return ntab;
}

function eqBytes(buf, cs, s, len) {
  if (len > 32) return buf.compare(buf, cs, cs + len, s, s + len) === 0;
  for (let j = 0; j < len; j++) {
    if (buf[cs + j] !== buf[s + j]) return false;
  }
  return true;
}

function compact(buf, kept, keptLen) {
  let pos = 0;
  let runS = -1;
  let runE = -1;
  for (let i = keptLen - 2; i >= 0; i -= 2) {
    const s = kept[i];
    const e = kept[i + 1] + 1;
    if (s === runE) {
      runE = e;
    } else {
      if (runS >= 0) {
        const rl = runE - runS;
        if (pos !== runS) {
          if (rl <= 64) {
            for (let j = 0; j < rl; j++) buf[pos + j] = buf[runS + j];
          } else {
            buf.copyWithin(pos, runS, runE);
          }
        }
        pos += rl;
      }
      runS = s;
      runE = e;
    }
  }
  if (runS >= 0) {
    const rl = runE - runS;
    if (pos !== runS) buf.copyWithin(pos, runS, runE);
    pos += rl;
  }
  return pos;
}

function tableCap(n, estLines) {
  let target = n / 8;
  const byLines = estLines / 1.1;
  if (byLines < target) target = byLines;
  let cap = 1024;
  while (cap < target) cap <<= 1;
  return cap;
}

// Backward byte scan with the table work inline.
function dedupInline(buf, n, u32, estLines) {
  let cap = tableCap(n, estLines);
  let shift = 32 - (31 - Math.clz32(cap));
  let tab = new Int32Array(cap * 3);
  let tlen = cap * 3;
  let count = 0;
  let growAt = (cap * 0.88) | 0;
  const seen = new Uint8Array(65536);
  const kept = new Int32Array(n + 2);
  let keptLen = 0;

  let end = n;
  for (let i = n - 1; i >= 0; i--) {
    if (buf[i] !== 10) continue;
    const s = i + 1;
    const e = end;
    end = i;
    const len = e - s;
    if (len <= 2) {
      const key = buf[s] | (len === 2 ? buf[s + 1] << 8 : 0);
      if (seen[key]) continue;
      seen[key] = 1;
    } else {
      if (count >= growAt) {
        tab = growTab(tab, cap);
        cap <<= 1;
        shift--;
        tlen = cap * 3;
        growAt = (cap * 0.88) | 0;
      }
      if (len <= 8) {
        let a, b;
        if (len === 3) {
          a = buf[s] | (buf[s + 1] << 8) | (buf[s + 2] << 16);
          b = 0;
        } else if (len === 4) {
          a = buf[s] | (buf[s + 1] << 8) | (buf[s + 2] << 16) | (buf[s + 3] << 24);
          b = 0;
        } else {
          a = buf[s] | (buf[s + 1] << 8) | (buf[s + 2] << 16) | (buf[s + 3] << 24);
          const t = e - 4;
          b = buf[t] | (buf[t + 1] << 8) | (buf[t + 2] << 16) | (buf[t + 3] << 24);
        }
        const h = Math.imul(a, 2654435761) ^ b;
        let idx = (h >>> shift) * 3;
        let dup = false;
        for (;;) {
          const sa = tab[idx];
          if (sa === 0) {
            tab[idx] = a;
            tab[idx + 1] = b;
            tab[idx + 2] = len;
            count++;
            break;
          }
          if (sa === a && tab[idx + 1] === b && tab[idx + 2] === len) {
            dup = true;
            break;
          }
          idx += 3;
          if (idx >= tlen) idx -= tlen;
        }
        if (dup) continue;
      } else {
        let h = len ^ 0x9e3779b9;
        const sh = (s & 3) << 3;
        let w = s >> 2;
        const wEnd = w + ((len - 1) >> 2);
        if (sh === 0) {
          while (w < wEnd) {
            h = Math.imul(h ^ u32[w], 2654435761);
            w++;
          }
        } else {
          const sh2 = 32 - sh;
          while (w < wEnd) {
            h = Math.imul(h ^ ((u32[w] >>> sh) | (u32[w + 1] << sh2)), 2654435761);
            w++;
          }
        }
        const t = e - 4;
        const tw = t >> 2;
        const tsh = (t & 3) << 3;
        h = Math.imul(
          h ^ (tsh === 0 ? u32[tw] : (u32[tw] >>> tsh) | (u32[tw + 1] << (32 - tsh))),
          2654435761
        );
        h ^= h >>> 15;
        h |= 1;
        let idx = (h >>> shift) * 3;
        let dup = false;
        for (;;) {
          const sx = tab[idx];
          if (sx === 0) {
            tab[idx] = h;
            tab[idx + 1] = s + 1;
            tab[idx + 2] = len;
            count++;
            break;
          }
          if (sx === h && tab[idx + 2] === len && eqBytes(buf, tab[idx + 1] - 1, s, len)) {
            dup = true;
            break;
          }
          idx += 3;
          if (idx >= tlen) idx -= tlen;
        }
        if (dup) continue;
      }
    }
    kept[keptLen] = s;
    kept[keptLen + 1] = e;
    keptLen += 2;
  }
  return compact(buf, kept, keptLen);
}

// Collect line starts with a word-at-a-time backward scan, then
// process them from the last line to the first.
function dedupCollect(buf, n, u32, estLines) {
  let cap = tableCap(n, estLines);
  let shift = 32 - (31 - Math.clz32(cap));
  let tab = new Int32Array(cap * 3);
  let tlen = cap * 3;
  let count = 0;
  let growAt = (cap * 0.88) | 0;
  const seen = new Uint8Array(65536);
  const kept = new Int32Array(n + 2);
  let keptLen = 0;

  const starts = new Int32Array((n >> 1) + 2);
  let nStarts = 0;
  for (let w = (n - 1) >> 2; w >= 0; w--) {
    const word = u32[w];
    const x = word ^ 0x0a0a0a0a;
    if (((x - 0x01010101) & ~x & 0x80808080) !== 0) {
      for (let j = 3; j >= 0; j--) {
        const pos = (w << 2) + j;
        if (pos < n && buf[pos] === 10) starts[nStarts++] = pos + 1;
      }
    }
  }

  for (let k = 0; k < nStarts; k++) {
    const s = starts[k];
    const e = k === 0 ? n : starts[k - 1] - 1;
    const len = e - s;
    if (len <= 2) {
      const key = buf[s] | (len === 2 ? buf[s + 1] << 8 : 0);
      if (seen[key]) continue;
      seen[key] = 1;
    } else {
      if (count >= growAt) {
        tab = growTab(tab, cap);
        cap <<= 1;
        shift--;
        tlen = cap * 3;
        growAt = (cap * 0.88) | 0;
      }
      if (len <= 8) {
        let a, b;
        if (len === 3) {
          a = buf[s] | (buf[s + 1] << 8) | (buf[s + 2] << 16);
          b = 0;
        } else if (len === 4) {
          a = buf[s] | (buf[s + 1] << 8) | (buf[s + 2] << 16) | (buf[s + 3] << 24);
          b = 0;
        } else {
          a = buf[s] | (buf[s + 1] << 8) | (buf[s + 2] << 16) | (buf[s + 3] << 24);
          const t = e - 4;
          b = buf[t] | (buf[t + 1] << 8) | (buf[t + 2] << 16) | (buf[t + 3] << 24);
        }
        const h = Math.imul(a, 2654435761) ^ b;
        let idx = (h >>> shift) * 3;
        let dup = false;
        for (;;) {
          const sa = tab[idx];
          if (sa === 0) {
            tab[idx] = a;
            tab[idx + 1] = b;
            tab[idx + 2] = len;
            count++;
            break;
          }
          if (sa === a && tab[idx + 1] === b && tab[idx + 2] === len) {
            dup = true;
            break;
          }
          idx += 3;
          if (idx >= tlen) idx -= tlen;
        }
        if (dup) continue;
      } else {
        let h = len ^ 0x9e3779b9;
        const sh = (s & 3) << 3;
        let w = s >> 2;
        const wEnd = w + ((len - 1) >> 2);
        if (sh === 0) {
          while (w < wEnd) {
            h = Math.imul(h ^ u32[w], 2654435761);
            w++;
          }
        } else {
          const sh2 = 32 - sh;
          while (w < wEnd) {
            h = Math.imul(h ^ ((u32[w] >>> sh) | (u32[w + 1] << sh2)), 2654435761);
            w++;
          }
        }
        const t = e - 4;
        const tw = t >> 2;
        const tsh = (t & 3) << 3;
        h = Math.imul(
          h ^ (tsh === 0 ? u32[tw] : (u32[tw] >>> tsh) | (u32[tw + 1] << (32 - tsh))),
          2654435761
        );
        h ^= h >>> 15;
        h |= 1;
        let idx = (h >>> shift) * 3;
        let dup = false;
        for (;;) {
          const sx = tab[idx];
          if (sx === 0) {
            tab[idx] = h;
            tab[idx + 1] = s + 1;
            tab[idx + 2] = len;
            count++;
            break;
          }
          if (sx === h && tab[idx + 2] === len && eqBytes(buf, tab[idx + 1] - 1, s, len)) {
            dup = true;
            break;
          }
          idx += 3;
          if (idx >= tlen) idx -= tlen;
        }
        if (dup) continue;
      }
    }
    kept[keptLen] = s;
    kept[keptLen + 1] = e;
    keptLen += 2;
  }
  return compact(buf, kept, keptLen);
}

const inDir = process.env.MAKEFUN_INPUT_DIR || "/input";
const outDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
const name = readdirSync(inDir)[0];
const id = name.endsWith(".in") ? name.slice(0, -3) : name;
const data = readFileSync(inDir + "/" + name);
const size = data.length;
const buf = Buffer.allocUnsafeSlow(size + 5);
buf[0] = 10;
data.copy(buf, 1);

// Sample the first lines to estimate the average line length.
let pos = 0;
let sampled = 0;
while (sampled < 1024) {
  pos = buf.indexOf(10, pos + 1);
  if (pos < 0 || pos >= size) break;
  sampled++;
}

let out;
if (sampled === 0) {
  // A single line is its own answer.
  out = buf.subarray(1, size + 1);
} else {
  const avgLen = pos / sampled;
  const estLines = sampled < 1024 ? sampled + 1 : size / avgLen;
  const u32 = new Uint32Array(buf.buffer, buf.byteOffset, (size + 5) >> 2);
  const outLen =
    avgLen >= 16
      ? dedupCollect(buf, size, u32, estLines)
      : dedupInline(buf, size, u32, estLines);
  out = buf.subarray(0, outLen);
}
try {
  writeFileSync(outDir + "/" + id + ".out", out);
} catch {
  mkdirSync(outDir, { recursive: true });
  writeFileSync(outDir + "/" + id + ".out", out);
}
