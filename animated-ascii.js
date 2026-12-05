/*
 * MyMyMyLovely-Aishaaa — Animated ASCII Portraits & Live ASCII Video Engine
 * -------------------------------------------------------------------------
 * - Photos Mode (10): Animated ASCII portraits with blinking, gaze, hair wind & ripples
 * - Videos Mode (5): Zero-allocation 60 FPS live MP4-to-ASCII renderer (ASCII / Split / Video)
 * - Smart Audio: Saiyaara Reprise for Photos & silent clips; native audio for sound videos
 * - Desktop + Android/iOS Mobile optimized + ASCII Text Version exporter
 */
(() => {
  "use strict";

  const RAMP = ".,:-~=+*?!7%8@0";
  const BG_RAMP = " .,:;~-";
  const SCRAMBLE = "!<>-_\\/[]{}=+*^?#%@$&01";
  const FONT = "'Courier New', ui-monospace, Menlo, monospace";
  const CHAR_ASPECT = 0.6;
  const REVEAL_SECONDS = 1.6;
  const reduceMotion = matchMedia("(prefers-reduced-motion: reduce)").matches;

  const canvas = document.getElementById("portrait");
  const ctx = canvas.getContext("2d", { alpha: false });
  const topbar = document.getElementById("topbar");
  const videoEl = document.getElementById("asciiVideo");
  const videoControls = document.getElementById("videoControls");

  const gallery = Array.isArray(window.PORTRAIT_GALLERY) ? window.PORTRAIT_GALLERY : [];
  const videoGallery = Array.isArray(window.VIDEO_GALLERY) ? window.VIDEO_GALLERY : [];

  let mode = "photos"; // "photos" | "videos"
  let activePhotoIdx = 0;
  let activeVideoIdx = 0;
  let videoStyle = "ascii"; // "ascii" | "split" | "video"
  let settings = window.PORTRAIT_SETTINGS || {};
  let theme = localStorage.getItem("ascii-theme") || "dark";

  // Photo state
  let image = null;
  const imageCache = new Map();
  let cells = [];
  let grid = [];
  let eyes = [];
  let cols = 0, rows = 0, cellW = 0, cellH = 0, offsetX = 0, offsetY = 0;
  let stage = { x: 0, y: 0, w: 0, h: 0 };
  let bg = { cols: 0, rows: 0, w: 0, h: 0, skip: null };
  let mouseRadius = 180;
  let grain = null;
  let startTime = performance.now();
  let debug = false;
  let mobileMode = false;
  let lowPerfMode = false;
  let slowFrameStreak = 0;
  let lastFrameAt = performance.now();

  // Video ASCII state (pre-allocated typed arrays -> zero GC churn)
  const vSampleCv = document.createElement("canvas");
  const vSampleCtx = vSampleCv.getContext("2d", { willReadFrequently: true });
  let vCols = 0, vRows = 0, vCellW = 0, vCellH = 0, vOffX = 0, vOffY = 0;
  let vBucketHead = new Int32Array(4096).fill(-1);
  let vBucketNext = new Int32Array(0);
  let vCharIdx = new Uint8Array(0);
  let vActiveCols = new Int16Array(4096);
  let vActiveCount = 0;
  let lastVideoSampleAt = 0;
  let userMutedVideo = false;
  let customVideoUrl = null;
  let customVideoItem = null;

  // Precomputed 4096-entry RGB color tables (16x16x16) for zero per-frame string allocation
  const DARK_COLORS = new Array(4096);
  const PAPER_COLORS = new Array(4096);
  for (let idx = 0; idx < 4096; idx++) {
    const r4 = (idx >> 8) & 15;
    const g4 = (idx >> 4) & 15;
    const b4 = idx & 15;
    const dr = Math.min(255, Math.max(24, r4 * 17));
    const dg = Math.min(255, Math.max(24, g4 * 17));
    const db = Math.min(255, Math.max(24, b4 * 17));
    DARK_COLORS[idx] = `rgb(${dr},${dg},${db})`;
    const pr = Math.max(0, Math.min(200, Math.round(r4 * 11)));
    const pg = Math.max(0, Math.min(200, Math.round(g4 * 11)));
    const pb = Math.max(0, Math.min(200, Math.round(b4 * 11)));
    PAPER_COLORS[idx] = `rgb(${pr},${pg},${pb})`;
  }

  const mouse = { x: 0, y: 0, sx: 0, sy: 0, active: false, presence: 0 };
  const gaze = { x: 0, y: 0 };
  const ripples = [];
  const dust = Array.from({ length: 72 }, () => ({
    x: Math.random(), y: Math.random(), s: 0.25 + Math.random() * 0.75, p: Math.random() * 6.28,
  }));

  // ---------- Helpers ----------
  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  const smooth = (a, b, x) => { const t = clamp((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); };
  const easeOut = (x) => 1 - Math.pow(1 - clamp(x, 0, 1), 3);
  const hash = (a, b, c = 0) => {
    const s = Math.sin(a * 127.1 + b * 311.7 + c * 74.7) * 43758.5453;
    return s - Math.floor(s);
  };
  const pointInPoly = (x, y, poly) => {
    let inside = false;
    for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
      const [xi, yi] = poly[i], [xj, yj] = poly[j];
      if ((yi > y) !== (yj > y) && x < ((xj - xi) * (y - yi)) / (yj - yi) + xi) inside = !inside;
    }
    return inside;
  };
  const fmtTime = (sec) => {
    if (!Number.isFinite(sec) || sec < 0) return "0:00";
    const s = Math.floor(sec);
    return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, "0")}`;
  };

  // ---------- Background Music Engine ----------
  const bgMusic = document.getElementById("bgMusic");
  const btnMusic = document.getElementById("btnMusic");
  const musicLabel = document.getElementById("musicLabel");
  let userPausedMusic = false;
  let unlockAttached = false;

  function activeVideoUsesOwnAudio() {
    if (mode !== "videos") return false;
    const item = customVideoItem || videoGallery[activeVideoIdx];
    return !!(item && item.hasAudio !== false);
  }

  function syncMusicUI() {
    if (!btnMusic || !bgMusic) return;
    if (activeVideoUsesOwnAudio()) {
      const vPlaying = !videoEl.paused && !videoEl.muted;
      btnMusic.classList.toggle("playing", vPlaying);
      btnMusic.classList.toggle("needs-tap", !vPlaying && !userMutedVideo);
      if (musicLabel) musicLabel.textContent = vPlaying ? "Video ♪" : userMutedVideo ? "Muted" : "Tap ♪";
      return;
    }
    const isPlaying = !bgMusic.paused && !bgMusic.muted;
    btnMusic.classList.toggle("playing", isPlaying);
    btnMusic.classList.toggle("needs-tap", !isPlaying && !userPausedMusic);
    if (musicLabel) musicLabel.textContent = isPlaying ? "Playing" : userPausedMusic ? "Paused" : "Tap ♪";
  }

  function attachFirstGestureUnlock() {
    if (unlockAttached) return;
    unlockAttached = true;
    const unlock = async () => {
      if (activeVideoUsesOwnAudio()) {
        if (!userMutedVideo && videoEl) {
          try {
            videoEl.muted = false;
            videoEl.volume = 0.9;
            if (videoEl.paused) await videoEl.play();
          } catch (e) {}
        }
      } else if (!userPausedMusic && bgMusic) {
        try {
          bgMusic.muted = false;
          bgMusic.volume = 0.85;
          await bgMusic.play();
        } catch (e) {}
      }
      syncMusicUI();
      syncVideoControlUI();
    };
    window.addEventListener("pointerdown", unlock, { passive: true });
    window.addEventListener("touchstart", unlock, { passive: true });
    window.addEventListener("click", unlock, { passive: true });
    window.addEventListener("keydown", unlock, { passive: true });
  }

  async function attemptAutoplay() {
    if (!bgMusic || userPausedMusic || activeVideoUsesOwnAudio()) {
      syncMusicUI();
      return;
    }
    bgMusic.loop = true;
    bgMusic.volume = 0.85;
    try {
      bgMusic.muted = false;
      await bgMusic.play();
    } catch (err) {
      try {
        bgMusic.muted = true;
        await bgMusic.play();
      } catch (e) {}
      attachFirstGestureUnlock();
    }
    syncMusicUI();
  }

  if (btnMusic && bgMusic) {
    btnMusic.addEventListener("click", async (e) => {
      e.stopPropagation();
      if (activeVideoUsesOwnAudio()) {
        userMutedVideo = !videoEl.muted ? true : false;
        videoEl.muted = userMutedVideo;
        if (!userMutedVideo && videoEl.paused) {
          try { await videoEl.play(); } catch (err) {}
        }
        syncMusicUI();
        syncVideoControlUI();
        return;
      }
      if (bgMusic.paused || bgMusic.muted) {
        userPausedMusic = false;
        try {
          bgMusic.muted = false;
          bgMusic.volume = 0.85;
          await bgMusic.play();
        } catch (err) {}
      } else {
        userPausedMusic = true;
        bgMusic.pause();
      }
      syncMusicUI();
    });
    bgMusic.addEventListener("play", syncMusicUI);
    bgMusic.addEventListener("pause", syncMusicUI);
    bgMusic.addEventListener("volumechange", syncMusicUI);
  }

  // ---------- Stage & Layout Metrics ----------
  function computeAvailableRect() {
    const W = window.innerWidth, H = window.innerHeight;
    mobileMode = W <= 768 || matchMedia("(pointer: coarse)").matches;
    const barRect = topbar ? topbar.getBoundingClientRect() : null;
    const topPad = barRect ? Math.ceil(barRect.bottom) + 8 : 14;
    let bottomPad = mobileMode ? 12 : 16;
    if (mode === "videos" && videoControls && !videoControls.hidden) {
      const vcRect = videoControls.getBoundingClientRect();
      bottomPad = Math.max(bottomPad, Math.ceil(H - vcRect.top) + 10);
    }
    const sidePad = mobileMode ? 8 : 20;
    return {
      W, H,
      topPad,
      availW: Math.max(120, W - sidePad * 2),
      availH: Math.max(120, H - topPad - bottomPad)
    };
  }

  // ---------- Build Photo Grid ----------
  function build() {
    const { W, H, topPad, availW, availH } = computeAvailableRect();
    const dpr = Math.min(window.devicePixelRatio || 1, mobileMode ? 1.5 : 2);
    canvas.width = Math.round(W * dpr);
    canvas.height = Math.round(H * dpr);
    canvas.style.width = W + "px";
    canvas.style.height = H + "px";
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    stage = { x: 0, y: 0, w: W, h: H };

    if (mode === "videos") {
      buildVideoGrid(W, H, topPad, availW, availH);
      return;
    }
    if (!image) return;

    const imgAspect = image.width / image.height;
    const portraitH = Math.min(availH * 0.96, (availW * 0.96) / imgAspect);
    const targetCharSize = mobileMode ? 5.8 : 8.4;
    const minRows = mobileMode ? 44 : 50;
    const maxRows = mobileMode ? 82 : 114;

    rows = clamp(Math.round(portraitH / targetCharSize), minRows, maxRows);
    cols = Math.max(24, Math.round((rows * imgAspect) / CHAR_ASPECT));

    const rawW = cols * (portraitH / rows) * CHAR_ASPECT;
    const fitScale = rawW > availW * 0.96 ? (availW * 0.96) / rawW : 1;
    cellH = (portraitH * fitScale) / rows;
    cellW = cellH * CHAR_ASPECT;

    offsetX = (W - cols * cellW) / 2;
    offsetY = topPad + (availH - rows * cellH) / 2;
    mouseRadius = Math.max(90, Math.min(W, H) * 0.2);

    const off = document.createElement("canvas");
    off.width = cols;
    off.height = rows;
    const octx = off.getContext("2d", { willReadFrequently: true });
    octx.imageSmoothingQuality = "high";
    octx.drawImage(image, 0, 0, cols, rows);
    const px = octx.getImageData(0, 0, cols, rows).data;

    let hasTransparency = false;
    for (let k = 3; k < px.length; k += 4) {
      if (px[k] < 128) { hasTransparency = true; break; }
    }

    const lumAt = (c, r) => {
      const j = (clamp(r, 0, rows - 1) * cols + clamp(c, 0, cols - 1)) * 4;
      return (0.299 * px[j] + 0.587 * px[j + 1] + 0.114 * px[j + 2]) / 255;
    };
    const localMean = (c, r) => {
      let sum = 0, n = 0;
      for (let y = r - 2; y <= r + 2; y++) {
        for (let x = c - 3; x <= c + 3; x++) { sum += lumAt(x, y); n++; }
      }
      return sum / n;
    };

    const face = settings.face || { x: 0.5, y: 0.35, w: 0.18, h: 0.25 };
    const fcx = face.x * cols, fcy = face.y * rows;
    const hand = settings.hand && settings.hand.length > 2 ? settings.hand : null;
    const fingers = (settings.fingers || []).map((line) => line.map(([x, y]) => [x * cols, y * rows]));

    const distToLine = (c, r, pts) => {
      let best = 1e9, bestU = 0, total = 0, run = 0;
      for (let i = 1; i < pts.length; i++) total += Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]);
      for (let i = 1; i < pts.length; i++) {
        const [ax, ay] = pts[i - 1], [bx, by] = pts[i];
        const dx = bx - ax, dy = by - ay, len2 = dx * dx + dy * dy, len = Math.sqrt(len2);
        const k = clamp(((c - ax) * dx + (r - ay) * dy) / (len2 || 1), 0, 1);
        const d = Math.hypot((ax + dx * k - c) * CHAR_ASPECT, ay + dy * k - r);
        if (d < best) { best = d; bestU = (run + k * len) / (total || 1); }
        run += len;
      }
      return [best, bestU];
    };

    cells = [];
    grid = Array.from({ length: rows }, () => new Array(cols).fill(null));

    for (let r = 0; r < rows; r++) {
      for (let c = 0; c < cols; c++) {
        const i = (r * cols + c) * 4;
        if (hasTransparency && px[i + 3] < 128) continue;
        const R = px[i], G = px[i + 1], B = px[i + 2];
        const base = lumAt(c, r);
        const lifted = Math.pow(base, 0.88);
        const detail = base - localMean(c, r);
        const lum = clamp(lifted + detail * 1.2, 0.02, 1);

        const cell = { c, r, R, G, B, lum };
        const fd = Math.hypot((c - fcx) / (Math.max(0.04, face.w) * cols), (r - fcy) / (Math.max(0.04, face.h) * rows));
        const onBody = (settings.body || []).some((poly) => pointInPoly(c / cols, r / rows, poly));
        cell.hair = fd > 1 && base < 0.34 && !onBody
          ? clamp((fd - 1) * 1.2, 0, 1) * smooth(fcy - face.h * rows, rows * 0.75, r)
          : 0;
        cell.body = r / rows;
        cell.delay = 0.25 + clamp(fd / 3.4, 0, 1) * (REVEAL_SECONDS - 0.8) + hash(c, r) * 0.35;
        cell.seed = hash(r, c, 7);

        const inHand = hand && pointInPoly(c / cols, r / rows, hand);
        if (inHand && fingers.length) {
          let d1 = 1e9, d2 = 1e9, best = -1, along = 0;
          fingers.forEach((line, fi) => {
            const [d, u] = distToLine(c, r, line);
            if (d < d1) { d2 = d1; d1 = d; best = fi; along = u; } else if (d < d2) d2 = d;
          });
          if (d1 < 2.2) {
            cell.finger = best; cell.along = along;
            cell.crease = d2 - d1 < 0.6; cell.core = d1 < 0.7;
          }
        }

        if (cell.hair) {
          const strand = Math.floor((c + Math.sin(r * 0.08) * 2.5) / 1.5);
          cell.sPhase = hash(strand, 1) * 6.283;
          cell.sSpeed = 0.6 + hash(strand, 2) * 0.8;
          cell.strand = strand;
          cell.windSide = smooth(face.x - 0.05, face.x + 0.3, c / cols);
          const loose = c < 3 || c > cols - 4 || r < 3;
          const active = hash(strand, 4) > 0.72 || (loose && hash(strand, 5) > 0.45);
          cell.sAmp = active ? (0.55 + hash(strand, 3) * 0.85) * (0.3 + 0.7 * cell.windSide) : 0.08;
        }

        const edge = Math.min(c + 1, cols - c, r + 1, rows - r);
        cell.fade = edge <= 1 ? 0.72 : edge === 2 ? 0.88 : 1;

        cells.push(cell);
        grid[r][c] = cell;
      }
    }

    if (cells.length) {
      const sorted = cells.map((k) => k.lum).sort((a, b) => a - b);
      const lo = sorted[Math.floor(sorted.length * 0.02)] || 0;
      const hi = sorted[Math.floor(sorted.length * 0.98)] || 1;
      const span = Math.max(0.08, hi - lo);
      for (const k of cells) {
        k.lum = clamp(0.04 + ((k.lum - lo) / span) * 0.96, 0.04, 1);
      }
    }

    buildBackdropGrid(cellH, cellW, offsetX, offsetY, (gr, gc) => !!(grid[gr] && grid[gr][gc]));
    applyTheme();
    buildEyes();
  }

  function buildBackdropGrid(cH, cW, oX, oY, hasCellAt) {
    bg.h = cH * (mobileMode ? 2.8 : 2.1);
    bg.w = bg.h * CHAR_ASPECT;
    bg.cols = Math.ceil(stage.w / bg.w);
    bg.rows = Math.ceil(stage.h / bg.h);
    bg.skip = new Uint8Array(bg.cols * bg.rows);
    for (let r = 0; r < bg.rows; r++) {
      for (let c = 0; c < bg.cols; c++) {
        const gc = Math.floor((stage.x + (c + 0.5) * bg.w - oX) / cW);
        const gr = Math.floor((stage.y + (r + 0.5) * bg.h - oY) / cH);
        if (hasCellAt(gr, gc)) bg.skip[r * bg.cols + c] = 1;
      }
    }
  }

  // ---------- Build Live Video-to-ASCII Grid ----------
  function buildVideoGrid(W, H, topPad, availW, availH) {
    const vw = videoEl.videoWidth || 540;
    const vh = videoEl.videoHeight || 960;
    const vAspect = vw / vh;
    const fitH = Math.min(availH * 0.96, (availW * 0.96) / vAspect);
    const targetSize = mobileMode ? 8.0 : 9.4;
    const minR = mobileMode ? 36 : 42;
    const maxR = mobileMode ? 58 : 80;

    vRows = clamp(Math.round(fitH / targetSize), minR, maxR);
    vCols = Math.max(20, Math.round((vRows * vAspect) / CHAR_ASPECT));

    const rawW = vCols * (fitH / vRows) * CHAR_ASPECT;
    const fitScale = rawW > availW * 0.96 ? (availW * 0.96) / rawW : 1;
    vCellH = (fitH * fitScale) / vRows;
    vCellW = vCellH * CHAR_ASPECT;
    vOffX = (W - vCols * vCellW) / 2;
    vOffY = topPad + (availH - vRows * vCellH) / 2;
    mouseRadius = Math.max(90, Math.min(W, H) * 0.2);

    vSampleCv.width = vCols;
    vSampleCv.height = vRows;
    const total = vCols * vRows;
    if (vBucketNext.length < total) vBucketNext = new Int32Array(total);
    if (vCharIdx.length < total) vCharIdx = new Uint8Array(total);

    vBucketHead.fill(-1);
    vActiveCount = 0;
    buildBackdropGrid(vCellH, vCellW, vOffX, vOffY, (gr, gc) => gr >= 0 && gr < vRows && gc >= 0 && gc < vCols);
    lastVideoSampleAt = 0; // force immediate sample on next frame
    applyTheme();
  }

  function sampleVideoToAscii() {
    if (!vCols || !vRows || videoEl.readyState < 2) return false;
    vSampleCtx.drawImage(videoEl, 0, 0, vCols, vRows);
    const px = vSampleCtx.getImageData(0, 0, vCols, vRows).data;
    const dark = theme === "dark";
    const total = vCols * vRows;

    // Reset only previously active buckets
    for (let a = 0; a < vActiveCount; a++) {
      vBucketHead[vActiveCols[a]] = -1;
    }
    vActiveCount = 0;

    const rampMax = RAMP.length - 1;
    for (let i = 0; i < total; i++) {
      const j = i * 4;
      const R = px[j], G = px[j + 1], B = px[j + 2];
      const base = (0.299 * R + 0.587 * G + 0.114 * B) / 255;
      const lum = clamp(Math.pow(base, 0.78) * 1.08, 0.04, 1);
      const tone = dark ? lum : 1 - lum;
      const chIdx = Math.min(rampMax, Math.max(0, Math.round(tone * rampMax)));
      vCharIdx[i] = chIdx;

      // Normalize hue & lift brightness just like Photo mode so dark video frames stay vivid
      const grey = (R + G + B) * 0.3333;
      const r = Math.max(0, grey + (R - grey) * 1.28);
      const g = Math.max(0, grey + (G - grey) * 1.28);
      const b = Math.max(0, grey + (B - grey) * 1.28);
      const m = Math.max(r, g, b, 1);
      const value = dark ? (64 + lum * 191) : (180 - lum * 165);
      const sr = clamp((r / m) * value, 0, 255);
      const sg = clamp((g / m) * value, 0, 255);
      const sb = clamp((b / m) * value, 0, 255);
      const r4 = (sr >> 4) & 15;
      const g4 = (sg >> 4) & 15;
      const b4 = (sb >> 4) & 15;
      const colIdx = (r4 << 8) | (g4 << 4) | b4;

      if (vBucketHead[colIdx] === -1) {
        vActiveCols[vActiveCount++] = colIdx;
      }
      vBucketNext[i] = vBucketHead[colIdx];
      vBucketHead[colIdx] = i;
    }
    return true;
  }

  function applyTheme() {
    document.body.dataset.theme = theme;
    const dark = theme === "dark";
    for (const cell of cells) {
      const { lum, R, G, B } = cell;
      const tone = dark ? lum : 1 - lum;
      const n = clamp((tone - 0.02) / 0.96, 0, 1);
      const ink = Math.pow(n, 0.92) * (0.65 + 0.35 * cell.fade);
      cell.ink = ink;
      cell.ch = RAMP[clamp(Math.round(ink * (RAMP.length - 1)), 0, RAMP.length - 1)];

      const grey = (R + G + B) / 3;
      const sat = 1.28;
      let r = grey + (R - grey) * sat;
      let g = grey + (G - grey) * sat;
      let b = grey + (B - grey) * sat;
      const m = Math.max(r, g, b, 1);
      const value = dark ? (52 + ink * 203) : (175 - ink * 160);
      const floor = dark ? 22 : 0;
      const q = (v) => clamp(Math.round(v / 6) * 6, floor, 255);
      r = q((r / m) * value);
      g = q((g / m) * value);
      b = q((b / m) * value);
      cell.color = `rgb(${r},${g},${b})`;
      cell.alphaQ = Math.round(cell.fade * 25) / 25;
    }

    cells.sort((a, b) => (a.color < b.color ? -1 : a.color > b.color ? 1 : 0));

    if (!mobileMode) {
      const gCanvas = document.createElement("canvas");
      gCanvas.width = gCanvas.height = 140;
      const g = gCanvas.getContext("2d");
      const img = g.createImageData(140, 140);
      for (let i = 0; i < img.data.length; i += 4) {
        const v = Math.random() * 255;
        img.data[i] = img.data[i + 1] = img.data[i + 2] = v;
        img.data[i + 3] = 255;
      }
      g.putImageData(img, 0, 0);
      grain = ctx.createPattern(gCanvas, "repeat");
    } else {
      grain = null;
    }
    if (mode === "videos") lastVideoSampleAt = 0;
  }

  function buildEyes() {
    eyes = (settings.eyes || []).map((e) => {
      const cx = e.x * cols, cy = e.y * rows;
      const rx = Math.max((e.w * cols) / 2, 1.4);
      const ry = Math.max((e.h * rows) / 2, 1.3);
      const list = [];
      for (let r = Math.floor(cy - ry); r <= Math.ceil(cy + ry); r++) {
        for (let c = Math.floor(cx - rx); c <= Math.ceil(cx + rx); c++) {
          const cell = grid[r] && grid[r][c];
          if (!cell) continue;
          const u = (c - cx) / rx, v = (r - cy) / ry;
          if (u * u + v * v <= 1) { cell.eye = { u, v }; list.push(cell); }
        }
      }
      const lid = grid[Math.round(cy - ry - 1.5)]?.[Math.round(cx)] || list[0];
      for (const cell of list) cell.eye.lid = lid;
      return { cells: list, cx, cy, rx, ry };
    });
  }

  function blinkAmount(t) {
    const period = 4.2;
    const n = Math.floor(t / period);
    const local = t - n * period - hash(n, 3) * 1.5;
    const one = (x) => (x > 0 && x < 0.22 ? Math.sin((x / 0.22) * Math.PI) : 0);
    return Math.max(one(local), hash(n, 9) > 0.7 ? one(local - 0.3) : 0);
  }

  // ---------- Main Frame Loop ----------
  function frame() {
    requestAnimationFrame(frame);

    const now = performance.now();
    const dt = now - lastFrameAt;
    lastFrameAt = now;
    if (dt > 38 && dt < 250) {
      slowFrameStreak++;
      if (slowFrameStreak > 14) lowPerfMode = true;
    } else {
      slowFrameStreak = Math.max(0, slowFrameStreak - 1);
    }

    const W = window.innerWidth, H = window.innerHeight;
    const t = Math.max(0, (now - startTime) / 1000);
    const motion = calib && !calib.done ? 0 : reduceMotion ? 0.2 : 1;
    const dark = theme === "dark";

    ctx.fillStyle = dark ? "#050506" : "#f2f2f2";
    ctx.fillRect(0, 0, W, H);

    mouse.sx += (mouse.x - mouse.sx) * 0.16;
    mouse.sy += (mouse.y - mouse.sy) * 0.16;
    mouse.presence += ((mouse.active ? 1 : 0) - mouse.presence) * 0.08;

    for (let i = ripples.length - 1; i >= 0; i--) {
      if (t - ripples[i].t > 2.2) ripples.splice(i, 1);
    }

    if (mode === "videos") {
      drawBackdrop(t, motion, dark);
      drawVideoFrame(W, H, now, t, dark);
      if (dark && !lowPerfMode && videoStyle !== "video") drawBloom(W, H);
      drawLens(t, dark);
      return;
    }

    if (!cells.length) return;
    drawBackdrop(t, motion, dark);
    drawPhotoFrame(W, H, t, motion, dark);
    if (dark && !lowPerfMode) drawBloom(W, H);
    drawLens(t, dark);
  }

  function drawVideoFrame(W, H, now, t, dark) {
    if (!vCols || !vRows) return;
    const vidW = vCols * vCellW;
    const vidH = vRows * vCellH;

    if (videoEl.readyState >= 2) {
      if (videoStyle === "video") {
        ctx.drawImage(videoEl, vOffX, vOffY, vidW, vidH);
        return;
      }

      if (now - lastVideoSampleAt >= 33 || vActiveCount === 0) {
        if (sampleVideoToAscii()) lastVideoSampleAt = now;
      }

      if (videoStyle === "split") {
        // Right half: crisp original video
        ctx.save();
        ctx.beginPath();
        ctx.rect(vOffX + vidW * 0.5, vOffY, vidW * 0.5, vidH);
        ctx.clip();
        ctx.drawImage(videoEl, vOffX, vOffY, vidW, vidH);
        ctx.restore();

        // Left half: live ASCII video
        ctx.save();
        ctx.beginPath();
        ctx.rect(vOffX, vOffY, vidW * 0.5, vidH);
        ctx.clip();
        renderVideoAsciiCells(t, dark);
        ctx.restore();

        // Center divider line
        ctx.fillStyle = "rgba(255, 126, 182, 0.7)";
        ctx.fillRect(vOffX + vidW * 0.5 - 1, vOffY, 2, vidH);
      } else {
        renderVideoAsciiCells(t, dark);
      }
    } else {
      ctx.fillStyle = dark ? "#a0a0ad" : "#555";
      ctx.font = `600 13px ${FONT}`;
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText("Loading video...", W / 2, H / 2);
      ctx.textAlign = "left";
    }
  }

  function renderVideoAsciiCells(t, dark) {
    const palette = dark ? DARK_COLORS : PAPER_COLORS;
    const hasRipples = ripples.length > 0;
    const pres = mouse.presence;
    const mx = mouse.sx, my = mouse.sy;
    const R = mouseRadius, R2 = R * R;

    ctx.font = `bold ${vCellH * 1.12}px ${FONT}`;
    ctx.textBaseline = "top";
    ctx.globalAlpha = 1;

    for (let a = 0; a < vActiveCount; a++) {
      const colIdx = vActiveCols[a];
      ctx.fillStyle = palette[colIdx];
      let idx = vBucketHead[colIdx];
      while (idx !== -1) {
        const r = (idx / vCols) | 0;
        const c = idx - r * vCols;
        let x = vOffX + c * vCellW;
        let y = vOffY + r * vCellH;

        if (pres > 0.02) {
          const dx = x - mx, dy = y - my, d2 = dx * dx + dy * dy;
          if (d2 < R2) {
            const d = Math.sqrt(d2) || 1;
            const f = (1 - d2 / R2) * pres;
            const push = Math.sin(d * 0.1 - t * 6) * f * 3.5;
            x += (dx / d) * push;
            y += (dy / d) * push;
          }
        }
        if (hasRipples) {
          for (let ri = 0; ri < ripples.length; ri++) {
            const rp = ripples[ri];
            const age = t - rp.t;
            const radius = age * 380;
            const rdx = x - rp.x, rdy = y - rp.y, rd = Math.hypot(rdx, rdy);
            const band = 1 - Math.abs(rd - radius) / 50;
            if (band > 0) {
              const k = band * band * (1 - age / 2.2);
              x += (rdx / (rd || 1)) * k * 8;
              y += (rdy / (rd || 1)) * k * 8;
            }
          }
        }

        ctx.fillText(RAMP[vCharIdx[idx]], x, y);
        idx = vBucketNext[idx];
      }
    }
  }

  function drawPhotoFrame(W, H, t, motion, dark) {
    const face = settings.face || { x: 0.5, y: 0.35 };
    const eyeY = eyes.length ? eyes[0].cy / rows : face.y;
    const intro = easeOut(t / (REVEAL_SECONDS + 0.9));
    const fx = offsetX + face.x * cols * cellW;
    const fy = offsetY + (eyeY + (face.y - eyeY) * intro) * rows * cellH;
    const zoom = (1 + (1 - intro) * 0.14 * motion) *
                 (1 + motion * 0.025 * smooth(REVEAL_SECONDS, REVEAL_SECONDS + 4, t) * (0.5 - 0.5 * Math.cos(t * 0.18)));
    const driftX = Math.sin(t * 0.21) * (mobileMode ? 4 : 7) * motion;
    const driftY = Math.cos(t * 0.17) * (mobileMode ? 3 : 4) * motion;
    const breathe = Math.sin(t * 1.25) * motion;

    ctx.save();
    ctx.translate(fx + driftX, fy + driftY);
    ctx.scale(zoom, zoom);
    ctx.translate(-fx, -fy);

    const toWorld = (sx, sy) => [(sx - fx - driftX) / zoom + fx, (sy - fy - driftY) / zoom + fy];
    const [mx, my] = toWorld(mouse.sx, mouse.sy);
    const R = mouseRadius / zoom, R2 = R * R, pres = mouse.presence;

    if (pres > 0.01) {
      const spot = ctx.createRadialGradient(mx, my, 0, mx, my, R * 1.25);
      spot.addColorStop(0, dark ? `rgba(255,255,255,${0.12 * pres})` : `rgba(255,255,255,${0.45 * pres})`);
      spot.addColorStop(1, "rgba(0,0,0,0)");
      ctx.fillStyle = spot;
      ctx.fillRect(mx - R * 1.25, my - R * 1.25, R * 2.5, R * 2.5);
    }

    const eyeMidX = offsetX + (eyes.length ? eyes.reduce((s, e) => s + e.cx, 0) / eyes.length : cols * 0.5) * cellW;
    const eyeMidY = offsetY + (eyes.length ? eyes[0].cy : rows * 0.35) * cellH;
    const wanderX = Math.sin(t * 0.4) * 0.4, wanderY = Math.sin(t * 0.3) * 0.2;
    const targetX = wanderX + (clamp((mx - eyeMidX) / 280, -1, 1) - wanderX) * pres;
    const targetY = wanderY + (clamp((my - eyeMidY) / 280, -1, 1) - wanderY) * pres;
    gaze.x += (targetX - gaze.x) * 0.08;
    gaze.y += (targetY - gaze.y) * 0.08;

    const blink = blinkAmount(t);
    const wind = settings.wind || { x: 1, y: 0 };
    const chestX = offsetX + cols * cellW * 0.5;

    const rippleWorld = ripples.map((rp) => {
      const [rx, ry] = toWorld(rp.x, rp.y);
      return { x: rx, y: ry, age: t - rp.t };
    });

    ctx.font = `bold ${cellH * 1.12}px ${FONT}`;
    ctx.textBaseline = "top";
    let lastColor = "";
    let lastAlpha = -1;
    const glowing = [];
    const hasRipples = rippleWorld.length > 0;
    const hasCursor = pres > 0.01;
    const twinkleTick = Math.floor(t * 4);

    for (let idx = 0, len = cells.length; idx < len; idx++) {
      const cell = cells[idx];
      const p = (t - cell.delay) / 0.65;
      if (p <= 0) continue;

      let ch = cell.ch;
      let color = cell.color;
      let alpha = cell.alphaQ;
      if (p < 1) {
        alpha = Math.round(cell.fade * p * 20) / 20;
        ch = SCRAMBLE[(Math.floor(t * 28 + cell.seed * 100)) % SCRAMBLE.length];
      }

      let x = offsetX + cell.c * cellW;
      let y = offsetY + cell.r * cellH;
      let glow = 0;

      const lower = smooth(0.45, 1, cell.body);
      y -= breathe * 2.6 * lower;
      x += (x - chestX) * 0.005 * breathe * lower + Math.sin(t * 0.55) * 1.3 * lower * motion;

      if (cell.hair) {
        const w = cell.hair * motion * cell.sAmp;
        const sp = cell.sSpeed, ph = cell.sPhase;
        const gust = Math.pow(0.5 + 0.5 * Math.sin(t * sp + ph - cell.r * 0.09), 2);
        const flutter = Math.sin(t * sp * 3.1 + cell.r * 0.35 + ph * 2) * 0.25;
        x += (wind.x * gust * 2.1 + flutter) * w * cellW;
        y += (wind.y * gust * 2.1) * w * cellH * 0.55;
      }

      if (cell.finger !== undefined && p >= 1) {
        if (cell.crease) { ch = ":"; alpha *= 0.5; }
        else {
          if (cell.core) ch = "@";
          const wave = (t * 0.7 - cell.finger * 0.18) % 2.5;
          const glint = 1 - Math.abs(wave * 1.6 - cell.along) * 4;
          glow = Math.max(glow, cell.core ? 0.25 : 0.1, glint > 0 ? glint * 0.9 : 0);
        }
      }

      if (cell.eye && p >= 1) {
        const src = grid[cell.r - Math.round(gaze.y)]?.[cell.c - Math.round(gaze.x * 2)];
        if (src && src.eye && Math.abs(cell.eye.u) < 0.85) { ch = src.ch; color = src.color; }
        const lidLine = -1 + 2.2 * blink;
        if (cell.eye.v < lidLine - 0.35 && cell.eye.lid) { ch = cell.eye.lid.ch; color = cell.eye.lid.color; }
        else if (cell.eye.v < lidLine + 0.35 && blink > 0.05) { ch = "-"; color = dark ? "#2a2a2a" : "#111111"; }
      }

      if (hasCursor) {
        const dx = x - mx, dy = y - my, d2 = dx * dx + dy * dy;
        if (d2 < R2) {
          const d = Math.sqrt(d2) || 1;
          const f = Math.pow(1 - d2 / R2, 2) * pres;
          const wave = Math.sin(d * 0.09 - t * 6);
          const push = wave * f * 4.2 * motion;
          x += (dx / d) * push;
          y += (dy / d) * push;
          glow = Math.max(0, wave) * f * 0.55;
        }
      }

      if (hasRipples) {
        for (let ri = 0; ri < rippleWorld.length; ri++) {
          const rp = rippleWorld[ri];
          const radius = rp.age * 400;
          const rdx = x - rp.x, rdy = y - rp.y, rd = Math.hypot(rdx, rdy);
          const band = 1 - Math.abs(rd - radius) / 50;
          if (band > 0) {
            const k = band * band * (1 - rp.age / 2.2);
            x += (rdx / (rd || 1)) * k * 9;
            y += (rdy / (rd || 1)) * k * 9;
            glow = Math.max(glow, k);
          }
        }
      }

      if (p >= 1 && hash(cell.c, cell.r, twinkleTick) > 0.996) glow = Math.max(glow, 0.55);

      if (color !== lastColor) { ctx.fillStyle = color; lastColor = color; }
      if (alpha !== lastAlpha) { ctx.globalAlpha = alpha; lastAlpha = alpha; }
      ctx.fillText(ch, x, y);
      if (glow > 0.05) glowing.push(ch, x, y, glow * cell.fade);
    }

    if (glowing.length) {
      ctx.fillStyle = dark ? "#ffffff" : "#000000";
      for (let i = 0; i < glowing.length; i += 4) {
        ctx.globalAlpha = Math.min(1, glowing[i + 3] * 0.75);
        ctx.fillText(glowing[i], glowing[i + 1], glowing[i + 2]);
      }
    }
    ctx.globalAlpha = 1;

    if (debug) {
      ctx.globalAlpha = 0.45;
      ctx.drawImage(image, offsetX, offsetY, cols * cellW, rows * cellH);
      ctx.globalAlpha = 1;
      ctx.strokeStyle = "lime";
      ctx.lineWidth = 1.5;
      const f = settings.face || {};
      ctx.beginPath();
      ctx.ellipse(offsetX + f.x * cols * cellW, offsetY + f.y * rows * cellH, f.w * cols * cellW, f.h * rows * cellH, 0, 0, 6.29);
      for (const e of eyes) {
        ctx.moveTo(offsetX + (e.cx + e.rx) * cellW, offsetY + e.cy * cellH);
        ctx.ellipse(offsetX + e.cx * cellW, offsetY + e.cy * cellH, e.rx * cellW, e.ry * cellH, 0, 0, 6.29);
      }
      ctx.stroke();
    }
    ctx.restore();
  }

  function drawBackdrop(t, motion, dark) {
    if (!bg.cols || !bg.rows || !bg.skip) return;
    const S = stage;
    ctx.font = `${bg.h * 0.92}px ${FONT}`;
    ctx.textBaseline = "top";
    ctx.fillStyle = dark ? "rgb(190,190,200)" : "rgb(90,90,98)";
    const tm = t * motion;
    const fade = smooth(0, 1.2, t);
    for (let r = 0; r < bg.rows; r++) {
      for (let c = 0; c < bg.cols; c++) {
        if (bg.skip[r * bg.cols + c]) continue;
        const n = Math.sin(c * 0.09 + tm * 0.35) + Math.sin(r * 0.15 - tm * 0.25 + c * 0.03) +
                  Math.sin((c + r) * 0.05 + tm * 0.2);
        const v = (n + 3) / 6;
        const u = c / bg.cols, w = r / bg.rows;
        const beam = Math.exp(-Math.pow((u - 0.15 - w * 0.55) * 4.2, 2)) * (1 - w * 0.5);
        const level = v * (0.35 + beam * 0.9);
        if (level < 0.28) continue;
        ctx.globalAlpha = fade * clamp((level - 0.28) * (dark ? 0.8 : 0.55), 0, 0.4);
        ctx.fillText(BG_RAMP[clamp(Math.floor(level * BG_RAMP.length), 1, BG_RAMP.length - 1)], S.x + c * bg.w, S.y + r * bg.h);
      }
    }
    ctx.globalAlpha = 1;

    const dustCount = mobileMode ? 36 : dust.length;
    ctx.fillStyle = dark ? "rgba(255,255,255,0.32)" : "rgba(0,0,0,0.18)";
    for (let i = 0; i < dustCount; i++) {
      const d = dust[i];
      const x = S.x + ((d.x + t * 0.004 * d.s) % 1) * S.w;
      const y = S.y + ((d.y - t * 0.006 * d.s + 1) % 1) * S.h + Math.sin(t * 0.5 + d.p) * 7;
      ctx.fillRect(x, y, d.s * 1.8, d.s * 1.8);
    }
  }

  const bloomA = document.createElement("canvas");
  const bctxA = bloomA.getContext("2d");
  const bloomB = document.createElement("canvas");
  const bctxB = bloomB.getContext("2d");
  function drawBloom(W, H) {
    const divA = mobileMode ? 7 : 5;
    const divB = mobileMode ? 12 : 9;
    const aw = Math.max(16, Math.ceil(W / divA)), ah = Math.max(16, Math.ceil(H / divA));
    const bw = Math.max(10, Math.ceil(W / divB)), bh = Math.max(10, Math.ceil(H / divB));
    if (bloomA.width !== aw || bloomA.height !== ah) { bloomA.width = aw; bloomA.height = ah; }
    if (bloomB.width !== bw || bloomB.height !== bh) { bloomB.width = bw; bloomB.height = bh; }
    bctxA.clearRect(0, 0, aw, ah);
    bctxA.drawImage(canvas, 0, 0, aw, ah);
    bctxB.clearRect(0, 0, bw, bh);
    bctxB.drawImage(bloomA, 0, 0, bw, bh);

    ctx.save();
    ctx.globalCompositeOperation = "lighter";
    ctx.globalAlpha = mobileMode ? 0.28 : 0.34;
    ctx.drawImage(bloomB, 0, 0, W, H);
    ctx.restore();
  }

  function drawLens(t, dark) {
    const S = stage, cx = S.x + S.w / 2, cy = S.y + S.h / 2;
    const vig = ctx.createRadialGradient(cx, cy, S.h * 0.48, cx, cy, S.w * 0.72);
    vig.addColorStop(0, "rgba(0,0,0,0)");
    vig.addColorStop(1, dark ? "rgba(0,0,0,0.42)" : "rgba(0,0,0,0.18)");
    ctx.fillStyle = vig;
    ctx.fillRect(S.x, S.y, S.w, S.h);

    if (grain && !lowPerfMode) {
      ctx.save();
      ctx.globalAlpha = dark ? 0.04 : 0.05;
      ctx.globalCompositeOperation = "overlay";
      ctx.translate(Math.random() * 140, Math.random() * 140);
      ctx.fillStyle = grain;
      ctx.fillRect(S.x - 140, S.y - 140, S.w + 140, S.h + 140);
      ctx.restore();
    }

    const fadeIn = 1 - smooth(0, 0.7, t);
    if (fadeIn > 0) {
      ctx.fillStyle = `rgba(0,0,0,${fadeIn})`;
      ctx.fillRect(S.x, S.y, S.w, S.h);
    }
  }

  // ---------- Mode & Section Navigation ----------
  const welcome = document.getElementById("welcome");
  const toast = document.getElementById("toast");
  const sectionTabs = document.getElementById("sectionTabs");
  const modeButtons = Array.from(document.querySelectorAll("#modeTabs .mode-btn"));
  let toastTimer = null;

  const showToast = (html, durationMs = 0) => {
    clearTimeout(toastTimer);
    toast.innerHTML = html;
    toast.hidden = !html;
    if (html && durationMs > 0) {
      toastTimer = setTimeout(() => { if (!calib) showToast(""); }, durationMs);
    }
  };

  function renderSectionButtons() {
    if (!sectionTabs) return;
    const list = mode === "photos" ? gallery : videoGallery;
    const curIdx = mode === "photos" ? activePhotoIdx : activeVideoIdx;
    sectionTabs.classList.toggle("videos-grid", mode === "videos");

    sectionTabs.innerHTML = "";
    list.forEach((item, idx) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "section-btn" + (idx === curIdx ? " active" : "");
      btn.dataset.index = String(idx);
      btn.setAttribute("aria-label", item.label);
      btn.setAttribute("aria-pressed", idx === curIdx ? "true" : "false");
      btn.innerHTML = `<span class="tab-num">${item.shortLabel || (idx + 1)}</span>`;
      btn.addEventListener("click", (e) => {
        e.stopPropagation();
        selectItem(idx);
      });
      sectionTabs.appendChild(btn);
    });

    const prev = document.createElement("button");
    prev.type = "button";
    prev.className = "section-btn next-btn";
    prev.setAttribute("aria-label", "Previous");
    prev.title = "Previous (←)";
    prev.textContent = "‹";
    prev.addEventListener("click", (e) => { e.stopPropagation(); selectItem(curIdx - 1); });
    sectionTabs.appendChild(prev);

    const next = document.createElement("button");
    next.type = "button";
    next.className = "section-btn next-btn";
    next.setAttribute("aria-label", "Next");
    next.title = "Next (→)";
    next.textContent = "›";
    next.addEventListener("click", (e) => { e.stopPropagation(); selectItem(curIdx + 1); });
    sectionTabs.appendChild(next);
  }

  function updateActiveTab(idx) {
    if (!sectionTabs) return;
    const btns = sectionTabs.querySelectorAll(".section-btn[data-index]");
    btns.forEach((btn, i) => {
      const active = i === idx;
      btn.classList.toggle("active", active);
      btn.setAttribute("aria-pressed", active ? "true" : "false");
      if (active && btn.scrollIntoView) {
        btn.scrollIntoView({ behavior: "smooth", inline: "nearest", block: "nearest" });
      }
    });
  }

  function switchMode(newMode, updateHash = true) {
    mode = newMode;
    modeButtons.forEach((b) => {
      const active = b.dataset.mode === mode;
      b.classList.toggle("active", active);
      b.setAttribute("aria-selected", active ? "true" : "false");
    });

    if (videoControls) videoControls.hidden = mode !== "videos";
    renderSectionButtons();

    if (mode === "photos") {
      customVideoItem = null;
      if (videoEl) videoEl.pause();
      if (bgMusic && !userPausedMusic && bgMusic.paused) {
        attemptAutoplay();
      }
      selectItem(activePhotoIdx, updateHash);
    } else {
      selectItem(activeVideoIdx, updateHash);
    }
    syncMusicUI();
  }

  modeButtons.forEach((btn) => {
    btn.addEventListener("click", (e) => {
      e.stopPropagation();
      const targetMode = btn.dataset.mode;
      if (targetMode && targetMode !== mode) switchMode(targetMode);
    });
  });

  function selectItem(idx, updateHash = true) {
    if (mode === "photos") {
      if (!gallery.length) return;
      activePhotoIdx = ((idx % gallery.length) + gallery.length) % gallery.length;
      const item = gallery[activePhotoIdx];
      calib = null;
      updateActiveTab(activePhotoIdx);
      if (updateHash) history.replaceState(null, "", `#pic-${activePhotoIdx + 1}`);
      loadPhoto(item.src, item.settings);
      showToast(`${item.label}: ${item.title}`, 2000);
    } else {
      if (!videoGallery.length) return;
      customVideoItem = null;
      activeVideoIdx = ((idx % videoGallery.length) + videoGallery.length) % videoGallery.length;
      const item = videoGallery[activeVideoIdx];
      updateActiveTab(activeVideoIdx);
      if (updateHash) history.replaceState(null, "", `#vid-${activeVideoIdx + 1}`);
      loadVideo(item);
      showToast(`${item.label}: ${item.title}`, 2200);
    }
  }

  function loadPhoto(src, newSettings) {
    const cached = imageCache.get(src);
    if (cached && cached.complete && cached.naturalWidth > 0) {
      image = cached;
      if (newSettings) settings = newSettings;
      startTime = performance.now();
      build();
      if (welcome) welcome.hidden = true;
      return;
    }
    const img = new Image();
    img.onload = () => {
      imageCache.set(src, img);
      image = img;
      if (newSettings) settings = newSettings;
      startTime = performance.now();
      build();
      if (welcome) welcome.hidden = true;
    };
    img.onerror = () => showToast("Could not load this image.", 4000);
    img.src = src;
  }

  async function loadVideo(item) {
    if (!videoEl || !item) return;
    startTime = performance.now();
    vBucketHead.fill(-1);
    vActiveCount = 0;

    if (item.hasAudio === false) {
      // Silent clip: keep Saiyaara Reprise playing & keep video muted
      videoEl.muted = true;
      if (bgMusic && !userPausedMusic && bgMusic.paused) attemptAutoplay();
    } else {
      // Video has its own music/audio: pause BGM so songs don't clash
      if (bgMusic && !bgMusic.paused) bgMusic.pause();
      videoEl.muted = userMutedVideo;
      videoEl.volume = 0.9;
    }

    videoEl.src = item.src;
    videoEl.load();
    build();
    if (welcome) welcome.hidden = true;

    try {
      await videoEl.play();
    } catch (err) {
      // Autoplay with sound blocked -> start muted & unlock on first tap
      try {
        videoEl.muted = true;
        await videoEl.play();
      } catch (e) {}
      attachFirstGestureUnlock();
    }
    syncVideoControlUI();
    syncMusicUI();
  }

  function preloadGallery() {
    let delay = 250;
    gallery.forEach((item, i) => {
      if (i === activePhotoIdx) return;
      setTimeout(() => {
        const pre = new Image();
        pre.onload = () => imageCache.set(item.src, pre);
        pre.src = item.src;
      }, delay);
      delay += 120;
    });
  }

  // ---------- Video Controls Bar ----------
  const btnVidPlay = document.getElementById("btnVidPlay");
  const btnVidMute = document.getElementById("btnVidMute");
  const videoSeek = document.getElementById("videoSeek");
  const videoTime = document.getElementById("videoTime");
  const btnVidStyle = document.getElementById("btnVidStyle");

  function syncVideoControlUI() {
    if (!videoEl) return;
    if (btnVidPlay) btnVidPlay.textContent = videoEl.paused ? "▶" : "⏸";
    if (btnVidMute) btnVidMute.textContent = videoEl.muted ? "🔇" : "🔊";
    if (videoTime) videoTime.textContent = `${fmtTime(videoEl.currentTime)} / ${fmtTime(videoEl.duration)}`;
    if (videoSeek && Number.isFinite(videoEl.duration) && videoEl.duration > 0) {
      videoSeek.value = String((videoEl.currentTime / videoEl.duration) * 100);
    }
    if (btnVidStyle) {
      btnVidStyle.textContent = videoStyle === "ascii" ? "ASCII" : videoStyle === "split" ? "Split" : "Video";
    }
  }

  if (videoEl) {
    videoEl.addEventListener("loadedmetadata", () => {
      if (mode === "videos") build();
      syncVideoControlUI();
    });
    videoEl.addEventListener("timeupdate", syncVideoControlUI);
    videoEl.addEventListener("play", () => { syncVideoControlUI(); syncMusicUI(); });
    videoEl.addEventListener("pause", () => { syncVideoControlUI(); syncMusicUI(); });
    videoEl.addEventListener("volumechange", () => { syncVideoControlUI(); syncMusicUI(); });
  }

  if (btnVidPlay) {
    btnVidPlay.addEventListener("click", (e) => {
      e.stopPropagation();
      if (videoEl.paused) videoEl.play().catch(() => {});
      else videoEl.pause();
    });
  }
  if (btnVidMute) {
    btnVidMute.addEventListener("click", (e) => {
      e.stopPropagation();
      userMutedVideo = !videoEl.muted;
      videoEl.muted = userMutedVideo;
      if (!userMutedVideo && activeVideoUsesOwnAudio() && bgMusic && !bgMusic.paused) {
        bgMusic.pause();
      }
      syncVideoControlUI();
      syncMusicUI();
    });
  }
  if (videoSeek) {
    videoSeek.addEventListener("input", () => {
      if (Number.isFinite(videoEl.duration) && videoEl.duration > 0) {
        videoEl.currentTime = (Number(videoSeek.value) / 100) * videoEl.duration;
        lastVideoSampleAt = 0;
      }
    });
  }
  if (btnVidStyle) {
    btnVidStyle.addEventListener("click", (e) => {
      e.stopPropagation();
      videoStyle = videoStyle === "ascii" ? "split" : videoStyle === "split" ? "video" : "ascii";
      syncVideoControlUI();
    });
  }

  // ---------- Upload Custom Photo or Video ----------
  function loadFile(file) {
    if (!file) return;
    if (file.type.startsWith("video/")) {
      if (customVideoUrl) URL.revokeObjectURL(customVideoUrl);
      customVideoUrl = URL.createObjectURL(file);
      customVideoItem = { id: 0, label: "Custom Video", title: file.name, src: customVideoUrl, hasAudio: true };
      if (mode !== "videos") {
        mode = "videos";
        modeButtons.forEach((b) => {
          const active = b.dataset.mode === "videos";
          b.classList.toggle("active", active);
          b.setAttribute("aria-selected", active ? "true" : "false");
        });
        if (videoControls) videoControls.hidden = false;
        renderSectionButtons();
      }
      if (sectionTabs) {
        sectionTabs.querySelectorAll(".section-btn").forEach((b) => b.classList.remove("active"));
      }
      loadVideo(customVideoItem);
      showToast(`Loaded video: ${file.name}`, 3000);
      return;
    }

    if (!file.type.startsWith("image/")) return;
    const reader = new FileReader();
    reader.onload = () => {
      if (mode !== "photos") switchMode("photos", false);
      if (sectionTabs) {
        sectionTabs.querySelectorAll(".section-btn").forEach((b) => {
          b.classList.remove("active");
          b.setAttribute("aria-pressed", "false");
        });
      }
      loadPhoto(reader.result, { face: { x: 0.5, y: 0.42, w: 0.18, h: 0.28 }, wind: { x: 1, y: -0.15 } });
      if (welcome) welcome.hidden = true;
      showToast("Photo loaded. Press <b>C</b> on desktop to calibrate eyes &amp; chin.", 5000);
    };
    reader.readAsDataURL(file);
  }

  window.addEventListener("dragover", (e) => e.preventDefault());
  window.addEventListener("drop", (e) => { e.preventDefault(); loadFile(e.dataTransfer.files[0]); });
  const picker = document.getElementById("picker");
  const welcomePicker = document.getElementById("welcomePicker");
  if (picker) picker.addEventListener("change", () => loadFile(picker.files[0]));
  if (welcomePicker) welcomePicker.addEventListener("change", () => loadFile(welcomePicker.files[0]));

  // ---------- ASCII Text Version Modal ----------
  const textModal = document.getElementById("textModal");
  const asciiTextOutput = document.getElementById("asciiTextOutput");
  const btnText = document.getElementById("btnText");
  const btnCopyText = document.getElementById("btnCopyText");
  const btnDownloadText = document.getElementById("btnDownloadText");
  const btnCloseText = document.getElementById("btnCloseText");

  function generateAsciiText() {
    if (mode === "videos") {
      if (!vCols || !vRows) return "";
      sampleVideoToAscii();
      const lines = [];
      for (let r = 0; r < vRows; r++) {
        let line = "";
        const base = r * vCols;
        for (let c = 0; c < vCols; c++) {
          line += RAMP[vCharIdx[base + c]] || ".";
        }
        lines.push(line);
      }
      return lines.join("\n");
    }
    if (!grid.length) return "";
    const lines = [];
    for (let r = 0; r < rows; r++) {
      let line = "";
      for (let c = 0; c < cols; c++) {
        const cell = grid[r][c];
        line += cell ? cell.ch : " ";
      }
      lines.push(line);
    }
    return lines.join("\n");
  }

  function openTextModal() {
    if (!textModal || !asciiTextOutput) return;
    asciiTextOutput.textContent = generateAsciiText();
    textModal.hidden = false;
  }
  function closeTextModal() { if (textModal) textModal.hidden = true; }

  if (btnText) btnText.addEventListener("click", (e) => { e.stopPropagation(); openTextModal(); });
  if (btnCloseText) btnCloseText.addEventListener("click", closeTextModal);
  if (textModal) textModal.addEventListener("click", (e) => { if (e.target === textModal) closeTextModal(); });
  if (btnCopyText) {
    btnCopyText.addEventListener("click", async () => {
      const txt = asciiTextOutput ? asciiTextOutput.textContent : "";
      if (!txt) return;
      try {
        await navigator.clipboard.writeText(txt);
        showToast("ASCII text copied!", 2000);
      } catch (err) {
        const ta = document.createElement("textarea");
        ta.value = txt;
        document.body.appendChild(ta);
        ta.select();
        document.execCommand("copy");
        ta.remove();
        showToast("ASCII text copied!", 2000);
      }
    });
  }
  if (btnDownloadText) {
    btnDownloadText.addEventListener("click", () => {
      const txt = asciiTextOutput ? asciiTextOutput.textContent : "";
      if (!txt) return;
      const blob = new Blob([txt], { type: "text/plain;charset=utf-8" });
      const a = document.createElement("a");
      a.download = mode === "videos"
        ? `mymymylovely-aishaaa-video-${activeVideoIdx + 1}.txt`
        : `mymymylovely-aishaaa-picture-${activePhotoIdx + 1}.txt`;
      a.href = URL.createObjectURL(blob);
      a.click();
      setTimeout(() => URL.revokeObjectURL(a.href), 1000);
    });
  }

  // ---------- Set-up Mode (press C on Photos) ----------
  let calib = null;
  const CALIB_STEPS = [
    "the centre of the eye on the <b>left</b> of the screen",
    "the centre of the eye on the <b>right</b> of the screen",
    "the <b>bottom of the chin</b>"
  ];
  function startCalib() {
    if (mode !== "photos" || !image) return;
    calib = { pts: [] };
    startTime = performance.now() - 60000;
    showToast(`Set-up 1/3: click ${CALIB_STEPS[0]}. <i>(Esc to cancel)</i>`);
  }
  function calibClick(x, y) {
    calib.pts.push([(x - offsetX) / (cols * cellW), (y - offsetY) / (rows * cellH)]);
    const n = calib.pts.length;
    if (n < 3) { showToast(`Set-up ${n + 1}/3: click ${CALIB_STEPS[n]}.`); return; }
    const [[lx, ly], [rx, ry], [, chinY]] = calib.pts;
    const dx = Math.abs(rx - lx), eyeY = (ly + ry) / 2, aspect = image.width / image.height;
    const r3 = (v) => Math.round(v * 1000) / 1000;
    const ew = r3(dx * 0.45), eh = r3(dx * 0.45 * aspect * 0.42);
    const eyesSet = [{ x: r3(lx), y: r3(ly), w: ew, h: eh }, { x: r3(rx), y: r3(ry), w: ew, h: eh }];
    const faceSet = { x: r3((lx + rx) / 2), y: r3(eyeY + (chinY - eyeY) * 0.25), w: r3(dx), h: r3((chinY - eyeY) * 0.83) };
    settings = Object.assign({}, settings, { eyes: eyesSet, face: faceSet });
    calib = null;
    build();
    const code = `eyes: [\n    ${JSON.stringify(eyesSet[0])},\n    ${JSON.stringify(eyesSet[1])}\n  ],\n  face: ${JSON.stringify(faceSet)},`
      .replace(/"(\w+)":/g, "$1: ").replace(/,(?=\w)/g, ", ");
    if (navigator.clipboard) navigator.clipboard.writeText(code).catch(() => {});
    showToast(`Done! Settings copied:<pre>${code}</pre><i>Press D to inspect. Click anywhere to close.</i>`);
    calib = { done: true };
  }

  // ---------- Toolbar Buttons ----------
  function toggleTheme() {
    theme = theme === "dark" ? "paper" : "dark";
    localStorage.setItem("ascii-theme", theme);
    applyTheme();
  }
  function replayActive() {
    startTime = performance.now();
    if (mode === "videos" && videoEl) {
      videoEl.currentTime = 0;
      videoEl.play().catch(() => {});
    }
  }
  function saveFramePNG() {
    const dpr = canvas.width / window.innerWidth;
    const out = document.createElement("canvas");
    out.width = Math.round(stage.w * dpr);
    out.height = Math.round(stage.h * dpr);
    out.getContext("2d").drawImage(canvas, 0, 0, out.width, out.height, 0, 0, out.width, out.height);
    const a = document.createElement("a");
    a.download = mode === "videos"
      ? `mymymylovely-aishaaa-video-${activeVideoIdx + 1}.png`
      : `mymymylovely-aishaaa-picture-${activePhotoIdx + 1}.png`;
    a.href = out.toDataURL("image/png");
    a.click();
  }

  const btnTheme = document.getElementById("btnTheme");
  const btnReplay = document.getElementById("btnReplay");
  const btnSave = document.getElementById("btnSave");
  if (btnTheme) btnTheme.addEventListener("click", (e) => { e.stopPropagation(); toggleTheme(); });
  if (btnReplay) btnReplay.addEventListener("click", (e) => { e.stopPropagation(); replayActive(); });
  if (btnSave) btnSave.addEventListener("click", (e) => { e.stopPropagation(); saveFramePNG(); });

  // ---------- Pointer, Touch & Keyboard ----------
  const setMouse = (x, y) => {
    if (!mouse.active && mouse.presence < 0.05) { mouse.sx = x; mouse.sy = y; }
    mouse.x = x; mouse.y = y; mouse.active = true;
  };
  window.addEventListener("pointermove", (e) => setMouse(e.clientX, e.clientY), { passive: true });
  window.addEventListener("touchmove", (e) => {
    if (e.touches && e.touches[0]) setMouse(e.touches[0].clientX, e.touches[0].clientY);
  }, { passive: true });
  document.addEventListener("pointerleave", () => { mouse.active = false; });
  window.addEventListener("blur", () => { mouse.active = false; });

  window.addEventListener("pointerdown", (e) => {
    if (e.target.closest && e.target.closest("#topbar, #videoControls, #welcome, #textModal, #toast")) return;
    if (calib && calib.done) { calib = null; showToast(""); return; }
    if (calib) { calibClick(e.clientX, e.clientY); return; }
    setMouse(e.clientX, e.clientY);
    ripples.push({ x: e.clientX, y: e.clientY, t: (performance.now() - startTime) / 1000 });
  });

  window.addEventListener("keydown", (e) => {
    const k = e.key.toLowerCase();
    const listLen = mode === "photos" ? gallery.length : videoGallery.length;
    const cur = mode === "photos" ? activePhotoIdx : activeVideoIdx;
    const num = Number(k);
    if (k.length === 1 && num >= 1 && num <= listLen) { selectItem(num - 1); return; }
    if (e.key === "ArrowRight" && listLen) { selectItem(cur + 1); return; }
    if (e.key === "ArrowLeft" && listLen) { selectItem(cur - 1); return; }
    if (k === "v") { switchMode(mode === "photos" ? "videos" : "photos"); return; }
    if (k === " " && mode === "videos" && videoEl) {
      e.preventDefault();
      if (videoEl.paused) videoEl.play().catch(() => {}); else videoEl.pause();
      return;
    }
    if (k === "t") toggleTheme();
    if (k === "s") saveFramePNG();
    if (k === "r") replayActive();
    if (k === "d") debug = !debug;
    if (k === "c") startCalib();
    if (k === "escape") {
      if (textModal && !textModal.hidden) closeTextModal();
      if (calib) { calib = null; showToast(""); }
    }
  });

  let resizeTimer;
  window.addEventListener("resize", () => {
    clearTimeout(resizeTimer);
    resizeTimer = setTimeout(build, 140);
  });

  // ---------- Init ----------
  build();
  attemptAutoplay();

  const vidMatch = window.location.hash.match(/^#vid-(\d+)$/);
  const picMatch = window.location.hash.match(/^#pic-(\d+)$/);

  if (window.PORTRAIT_SRC) {
    renderSectionButtons();
    loadPhoto(window.PORTRAIT_SRC);
  } else if (vidMatch && videoGallery.length) {
    activeVideoIdx = clamp(Number(vidMatch[1]) - 1, 0, videoGallery.length - 1);
    switchMode("videos", false);
    setTimeout(preloadGallery, 400);
  } else if (gallery.length) {
    activePhotoIdx = picMatch ? clamp(Number(picMatch[1]) - 1, 0, gallery.length - 1) : 0;
    switchMode("photos", false);
    setTimeout(preloadGallery, 300);
  } else if (welcome) {
    welcome.hidden = false;
  }

  requestAnimationFrame(frame);
})();
