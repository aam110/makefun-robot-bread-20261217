// One Image: A Friendly Robot Trying to Bake Bread
// A tiny flour-dusted robot on tiptoe on a wobbly stool, hoisting a
// hilariously lopsided sourdough loaf overhead like a trophy.
// Node 22 stdlib only. Own SDF rasterizer + PNG encoder. Deterministic.
import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { deflateSync } from "node:zlib";

const W = 1024, H = 1024;
const px = new Uint8ClampedArray(W * H * 4);

type Col = [number, number, number, number];
type Fn = (x: number, y: number) => Col;
const C = (r: number, g: number, b: number, a = 255): Col => [r, g, b, a];
const mix = (a: Col, b: Col, t: number): Col => [
  a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t,
  a[2] + (b[2] - a[2]) * t, a[3] + (b[3] - a[3]) * t,
];
const clamp01 = (v: number) => v < 0 ? 0 : v > 1 ? 1 : v;
// deterministic hash noise in [0,1)
const hash = (x: number, y: number) => {
  let n = (x * 374761393 + y * 668265263) | 0;
  n = (n ^ (n >> 13)) | 0; n = Math.imul(n, 1274126177);
  return ((n ^ (n >> 16)) >>> 0) / 4294967296;
};
const solid = (c: Col): Fn => () => c;
const vgrad = (top: Col, bot: Col, y0: number, y1: number): Fn =>
  (_x, y) => mix(top, bot, clamp01((y - y0) / (y1 - y0)));
const rgrad = (cx: number, cy: number, r: number, inner: Col, outer: Col): Fn =>
  (x, y) => mix(inner, outer, clamp01(Math.hypot(x - cx, y - cy) / r));

// ---- rasterizer: paint where sdf(x,y) <= 0, 1px analytic AA (feather widens) ----
function paint(x0: number, y0: number, x1: number, y1: number,
  sdf: (x: number, y: number) => number, fn: Fn, feather = 1) {
  const ix0 = Math.max(0, Math.floor(x0)), iy0 = Math.max(0, Math.floor(y0));
  const ix1 = Math.min(W - 1, Math.ceil(x1)), iy1 = Math.min(H - 1, Math.ceil(y1));
  for (let y = iy0; y <= iy1; y++) for (let x = ix0; x <= ix1; x++) {
    const d = sdf(x + 0.5, y + 0.5);
    const cov = clamp01(0.5 - d / feather);
    if (cov <= 0) continue;
    const c = fn(x, y), a = (c[3] / 255) * cov, i = (y * W + x) * 4;
    px[i] = c[0] * a + px[i] * (1 - a);
    px[i + 1] = c[1] * a + px[i + 1] * (1 - a);
    px[i + 2] = c[2] * a + px[i + 2] * (1 - a);
    px[i + 3] = 255;
  }
}
const rot = (x: number, y: number, cx: number, cy: number, deg: number) => {
  const t = deg * Math.PI / 180, co = Math.cos(t), si = Math.sin(t);
  const dx = x - cx, dy = y - cy;
  return [cx + dx * co + dy * si, cy - dx * si + dy * co] as const;
};
function ell(cx: number, cy: number, rx: number, ry: number, fn: Fn, deg = 0, feather = 1) {
  const r = Math.max(rx, ry) + feather + 2;
  paint(cx - r, cy - r, cx + r, cy + r, (x, y) => {
    const [lx, ly] = deg ? rot(x, y, cx, cy, deg) : [x, y] as const;
    const q = Math.hypot((lx - cx) / rx, (ly - cy) / ry);
    return (q - 1) * Math.min(rx, ry);
  }, fn, feather);
}
const circ = (cx: number, cy: number, r: number, fn: Fn, feather = 1) =>
  ell(cx, cy, r, r, fn, 0, feather);
function rrect(cx: number, cy: number, hw: number, hh: number, rad: number, fn: Fn, deg = 0, feather = 1) {
  const r = Math.hypot(hw, hh) + feather + 2;
  paint(cx - r, cy - r, cx + r, cy + r, (x, y) => {
    const [lx, ly] = deg ? rot(x, y, cx, cy, deg) : [x, y] as const;
    const qx = Math.abs(lx - cx) - (hw - rad), qy = Math.abs(ly - cy) - (hh - rad);
    return Math.hypot(Math.max(qx, 0), Math.max(qy, 0)) + Math.min(Math.max(qx, qy), 0) - rad;
  }, fn, feather);
}
function capsule(xa: number, ya: number, xb: number, yb: number, w: number, fn: Fn, feather = 1) {
  paint(Math.min(xa, xb) - w - 2, Math.min(ya, yb) - w - 2,
    Math.max(xa, xb) + w + 2, Math.max(ya, yb) + w + 2, (x, y) => {
      const dx = xb - xa, dy = yb - ya, L2 = dx * dx + dy * dy;
      const t = L2 ? clamp01(((x - xa) * dx + (y - ya) * dy) / L2) : 0;
      return Math.hypot(x - xa - dx * t, y - ya - dy * t) - w;
    }, fn, feather);
}
function poly(pts: [number, number][], fn: Fn, feather = 1) {
  let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
  for (const [x, y] of pts) { x0 = Math.min(x0, x); y0 = Math.min(y0, y); x1 = Math.max(x1, x); y1 = Math.max(y1, y); }
  paint(x0 - 2, y0 - 2, x1 + 2, y1 + 2, (x, y) => {
    let d = 1e9, inside = false;
    for (let i = 0, j = pts.length - 1; i < pts.length; j = i++) {
      const [xi, yi] = pts[i], [xj, yj] = pts[j];
      const dx = xj - xi, dy = yj - yi, L2 = dx * dx + dy * dy;
      const t = L2 ? clamp01(((x - xi) * dx + (y - yi) * dy) / L2) : 0;
      d = Math.min(d, Math.hypot(x - xi - dx * t, y - yi - dy * t));
      if ((yi > y) !== (yj > y) && x < (xj - xi) * (y - yi) / (yj - yi) + xi) inside = !inside;
    }
    return inside ? -d : d;
  }, fn, feather);
}
// stroked arc (angles in degrees, 0 = +x, positive clockwise on screen)
function arc(cx: number, cy: number, r: number, a0: number, a1: number, w: number, fn: Fn, feather = 1) {
  const steps = Math.max(8, Math.floor(Math.abs(a1 - a0) / 6));
  let prev: [number, number] | null = null;
  for (let i = 0; i <= steps; i++) {
    const t = (a0 + (a1 - a0) * i / steps) * Math.PI / 180;
    const p: [number, number] = [cx + r * Math.cos(t), cy + r * Math.sin(t)];
    if (prev) capsule(prev[0], prev[1], p[0], p[1], w, fn, feather);
    prev = p;
  }
}
// stroked elliptical arc (for tray lip / bowl rim: shallow, never a deep circle)
function ellArc(cx: number, cy: number, rx: number, ry: number,
  a0: number, a1: number, w: number, fn: Fn, feather = 1) {
  let prev: [number, number] | null = null;
  for (let i = 0; i <= 32; i++) {
    const t = (a0 + (a1 - a0) * i / 32) * Math.PI / 180;
    const p: [number, number] = [cx + rx * Math.cos(t), cy + ry * Math.sin(t)];
    if (prev) capsule(prev[0], prev[1], p[0], p[1], w, fn, feather);
    prev = p;
  }
}
function bezier(p: [number, number][], w: number, fn: Fn, feather = 1) {
  let prev = p[0];
  for (let i = 1; i <= 24; i++) {
    const t = i / 24, u = 1 - t;
    const q: [number, number] = p.length === 3
      ? [u * u * p[0][0] + 2 * u * t * p[1][0] + t * t * p[2][0],
         u * u * p[0][1] + 2 * u * t * p[1][1] + t * t * p[2][1]]
      : [u ** 3 * p[0][0] + 3 * u * u * t * p[1][0] + 3 * u * t * t * p[2][0] + t ** 3 * p[3][0],
         u ** 3 * p[0][1] + 3 * u * u * t * p[1][1] + 3 * u * t * t * p[2][1] + t ** 3 * p[3][1]];
    capsule(prev[0], prev[1], q[0], q[1], w, fn, feather);
    prev = q;
  }
}
// soft white flour puff: cluster of translucent circles
function puff(cx: number, cy: number, r: number, a: number, seed: number) {
  for (let i = 0; i < 7; i++) {
    const ang = hash(seed, i) * 6.283, dist = hash(i, seed) * r * 0.55;
    circ(cx + Math.cos(ang) * dist, cy + Math.sin(ang) * dist * 0.7,
      r * (0.45 + hash(seed + i, 7) * 0.4), solid(C(255, 252, 244, a)), r * 0.55);
  }
}
function sparkle(cx: number, cy: number, r: number, c: Col) {
  poly([[cx, cy - r], [cx + r * 0.22, cy - r * 0.22], [cx + r, cy], [cx + r * 0.22, cy + r * 0.22],
    [cx, cy + r], [cx - r * 0.22, cy + r * 0.22], [cx - r, cy], [cx - r * 0.22, cy - r * 0.22]], solid(c));
}

// ============================== BACKDROP: warm kitchen ==============================
paint(0, 0, W, H, () => -1, vgrad(C(250, 226, 183), C(238, 196, 143), 0, 760));
// wall speckle / plaster texture
for (let i = 0; i < 1300; i++) {
  const x = hash(i, 11) * W, y = hash(11, i) * 760;
  circ(x, y, 1 + hash(i, 3) * 2.2, solid(C(214, 170, 116, 46)));
}
// teal tile backsplash band
paint(0, 618, W, 788, (_x, y) => Math.max(618 - y, y - 788),
  vgrad(C(96, 160, 158), C(66, 128, 130), 618, 788));
for (let x = 0; x <= W; x += 64) capsule(x, 618, x, 788, 2, solid(C(240, 230, 205, 90)));
for (let y = 618; y <= 788; y += 56) capsule(0, y, W, y, 2, solid(C(240, 230, 205, 90)));
for (let i = 0; i < 40; i++) // tile sheen flecks
  circ(hash(i, 21) * W, 625 + hash(21, i) * 155, 3 + hash(i, 5) * 7, solid(C(255, 255, 255, 26)), 8);

// window, upper left, with morning light
rrect(168, 212, 128, 168, 60, solid(C(146, 96, 58)));
rrect(168, 212, 112, 152, 48, vgrad(C(168, 216, 238), C(252, 236, 190), 60, 364));
circ(112, 140, 34, solid(C(255, 214, 92)));
circ(112, 140, 52, solid(C(255, 214, 92, 60)), 30);
ell(215, 150, 52, 20, solid(C(255, 255, 255, 215)), 0, 6);
ell(120, 205, 44, 16, solid(C(255, 255, 255, 180)), 0, 6);
ell(180, 366, 104, 44, solid(C(126, 178, 112)));          // hills, inside frame
ell(104, 378, 74, 36, solid(C(96, 154, 92)));
capsule(168, 62, 168, 362, 7, solid(C(146, 96, 58)));
capsule(58, 212, 278, 212, 7, solid(C(146, 96, 58)));
rrect(168, 388, 140, 13, 6, solid(C(168, 112, 66)));      // sill
// gingham curtains
for (const s of [-1, 1]) {
  const cx = 168 + s * 108;
  poly([[cx - 34, 52], [cx + 34, 52], [cx + s * 6, 300], [cx - s * 40, 318]],
    (x, y) => ((Math.floor(x / 18) + Math.floor(y / 18)) % 2)
      ? C(214, 84, 74) : C(246, 224, 200));
  circ(cx - s * 16, 312, 15, solid(C(196, 70, 62)));
}
capsule(28, 48, 308, 48, 6, solid(C(120, 78, 44)));
circ(28, 48, 11, solid(C(120, 78, 44))); circ(308, 48, 11, solid(C(120, 78, 44)));
// plant on sill
poly([[238, 388], [282, 388], [274, 348], [246, 348]], solid(C(198, 102, 66)));
for (let i = 0; i < 7; i++) {
  const a = -90 + (i - 3) * 26;
  ell(260 + Math.cos(a * Math.PI / 180) * 26, 340 + Math.sin(a * Math.PI / 180) * 26,
    22, 9, solid(C(74, 150, 84)), a);
}
// light rays slanting toward the hero
poly([[90, 120], [300, 90], [760, 700], [430, 760]], solid(C(255, 232, 170, 44)), 40);
poly([[70, 300], [250, 330], [640, 860], [330, 880]], solid(C(255, 232, 170, 34)), 40);

// shelves, upper right, with jars and bowls
for (const sy of [168, 292]) {
  rrect(838, sy + 44, 168, 11, 5, vgrad(C(176, 120, 70), C(138, 90, 50), sy + 33, sy + 55));
  poly([[700, sy + 55], [726, sy + 55], [700, sy + 88]], solid(C(110, 72, 42)));
  poly([[950, sy + 55], [976, sy + 55], [976, sy + 88]], solid(C(110, 72, 42)));
}
const jar = (cx: number, base: number, w: number, h: number, body: Col, lid: Col, fill: Col) => {
  rrect(cx, base - h / 2, w / 2, h / 2, 10, (x, y) =>
    mix(body, C(255, 255, 255), clamp01(1 - Math.abs(x - (cx - w * 0.22)) / (w * 0.3)) * 0.35));
  rrect(cx, base - h * 0.3, w / 2 - 5, h * 0.3, 8, solid(fill));
  rrect(cx, base - h - 7, w / 2 + 3, 9, 5, solid(lid));
};
jar(716, 212, 56, 74, C(206, 226, 228, 235), C(196, 84, 66), C(246, 238, 218));
jar(788, 212, 48, 58, C(206, 226, 228, 235), C(66, 128, 130), C(232, 178, 96));
jar(852, 212, 62, 86, C(206, 226, 228, 235), C(232, 168, 60), C(250, 246, 232));
jar(932, 212, 52, 64, C(206, 226, 228, 235), C(150, 96, 160), C(198, 120, 84));
jar(724, 336, 50, 62, C(206, 226, 228, 235), C(66, 128, 130), C(214, 96, 80));
jar(940, 336, 56, 72, C(206, 226, 228, 235), C(196, 84, 66), C(246, 238, 218));
// stacked bowls + teapot on lower shelf
for (let i = 0; i < 3; i++)
  ell(800, 322 - i * 20, 44 - i * 5, 17, solid([C(214, 96, 80), C(240, 190, 84), C(96, 160, 158)][i]));
ell(878, 306, 34, 28, rgrad(866, 292, 60, C(250, 170, 90), C(206, 110, 58)));
capsule(906, 296, 934, 278, 8, solid(C(206, 110, 58)));
arc(852, 300, 22, 110, 260, 6, solid(C(180, 92, 48)));
circ(878, 276, 9, solid(C(150, 80, 44)));
// hanging utensil rail, right
capsule(712, 408, 984, 408, 5, solid(C(110, 80, 54)));
const hang = (x: number, kind: number) => {
  capsule(x, 408, x, 448, 4, solid(C(90, 90, 96)));
  if (kind === 0) { capsule(x, 448, x, 512, 7, solid(C(178, 120, 70))); ell(x, 532, 19, 26, solid(C(196, 138, 84))); }
  if (kind === 1) { capsule(x, 448, x, 520, 6, solid(C(150, 156, 164))); ell(x, 540, 17, 24, solid(C(196, 202, 210))); ell(x, 540, 10, 16, solid(C(150, 158, 168))); }
  if (kind === 2) { for (let i = -2; i <= 2; i++) bezier([[x, 452], [x + i * 13, 500], [x + i * 6, 552]], 3.5, solid(C(170, 176, 184))); capsule(x, 448, x, 470, 8, solid(C(120, 78, 44))); }
  if (kind === 3) { capsule(x, 448, x, 512, 6, solid(C(150, 156, 164))); rrect(x, 540, 24, 30, 8, solid(C(196, 202, 210))); for (let i = 0; i < 3; i++) capsule(x - 12 + i * 12, 522, x - 12 + i * 12, 558, 3, solid(C(140, 148, 158))); }
};
hang(748, 0); hang(818, 1); hang(884, 2); hang(952, 3);
// wall clock + little framed picture, left mid
circ(120, 492, 52, solid(C(150, 96, 58))); circ(120, 492, 43, solid(C(252, 246, 230)));
capsule(120, 492, 120, 462, 5, solid(C(70, 52, 40)));
capsule(120, 492, 142, 504, 5, solid(C(70, 52, 40)));
circ(120, 492, 6, solid(C(196, 84, 66)));
rrect(248, 500, 56, 44, 6, solid(C(150, 96, 58)));
rrect(248, 500, 46, 34, 4, vgrad(C(170, 214, 236), C(250, 232, 190), 466, 534));
ell(248, 520, 34, 16, solid(C(232, 168, 84))); // tiny painted loaf in frame
arc(248, 512, 16, 200, 340, 4, solid(C(250, 240, 214)));
// bunting across the top corners
for (const [x0, x1, sag] of [[330, 700, 46], [700, 1024, 40]] as const) {
  bezier([[x0, 6], [(x0 + x1) / 2, sag * 2], [x1, 6]], 3, solid(C(150, 100, 64)));
  const cols = [C(214, 96, 80), C(240, 190, 84), C(96, 160, 158), C(246, 224, 200), C(150, 120, 190)];
  for (let i = 0; i < 6; i++) {
    const t = (i + 0.5) / 6, u = 1 - t;
    const bx = u * u * x0 + 2 * u * t * (x0 + x1) / 2 + t * t * x1;
    const by = 2 * u * t * sag * 2;
    poly([[bx - 24, by], [bx + 24, by], [bx, by + 46]], solid(cols[i % 5]));
  }
}

// counter + cabinets + oven
paint(0, 760, W, 806, (_x, y) => Math.max(760 - y, y - 806),
  vgrad(C(196, 140, 88), C(160, 108, 62), 760, 806));
for (let x = 0; x < W; x += 128) capsule(x, 762, x + 60, 804, 3, solid(C(140, 94, 52, 110)));
paint(0, 806, 330, H, (x, y) => Math.max(806 - y, x - 330), vgrad(C(86, 142, 140), C(58, 108, 108), 806, 1024));
paint(694, 806, W, H, (x, y) => Math.max(806 - y, 694 - x), vgrad(C(86, 142, 140), C(58, 108, 108), 806, 1024));
for (const cx of [88, 240]) {
  rrect(cx, 912, 62, 88, 10, solid(C(70, 124, 122)));
  rrect(cx, 912, 48, 74, 8, solid(C(80, 136, 134)));
  circ(cx + 38, 912, 7, solid(C(240, 200, 110)));
}
// oven, right, with warm glow
rrect(858, 912, 118, 96, 14, vgrad(C(84, 88, 98), C(52, 56, 66), 816, 1008));
rrect(858, 928, 92, 58, 12, rgrad(858, 928, 120, C(255, 176, 80), C(150, 62, 30)));
ell(858, 952, 52, 24, solid(C(120, 50, 26, 160))); // loaf silhouette baking inside
capsule(772, 852, 944, 852, 9, solid(C(196, 202, 210)));
for (let i = 0; i < 4; i++) circ(796 + i * 42, 828, 11, solid(C(40, 42, 50)));
circ(858, 928, 130, solid(C(255, 160, 70, 36)), 90);
// checkered floor centre
for (let row = 0; row < 4; row++) {
  const y0 = 856 + row * 44, y1 = y0 + 46, spread = row * 26;
  for (let colI = -1; colI < 6; colI++) {
    const xa = 330 - spread + colI * (72 + row * 10), xb = xa + 72 + row * 10;
    poly([[xa, y0], [xb, y0], [xb + 14, y1], [xa - 14, y1]],
      solid((row + colI) % 2 ? C(232, 206, 172) : C(178, 104, 78)));
  }
}
// counter props: mixing bowl, eggs, rolling pin, flour sack (left)
ell(150, 748, 86, 40, vgrad(C(224, 110, 88), C(178, 76, 60), 708, 788));
ell(150, 720, 86, 24, solid(C(250, 242, 224)));
ell(150, 722, 66, 16, solid(C(244, 226, 190))); // dough rising
capsule(196, 716, 252, 664, 9, solid(C(178, 120, 70)));
ell(150, 748, 86, 40, solid(C(0, 0, 0, 0))); // keep bowl silhouette crisp
ellArc(150, 742, 80, 34, 20, 160, 5, solid(C(255, 214, 190, 160)));
for (const [ex, ey] of [[292, 752], [326, 758], [308, 732]] as const) {
  ell(ex, ey, 17, 22, rgrad(ex - 5, ey - 7, 34, C(255, 250, 238), C(232, 208, 176)));
}
capsule(52, 700, 150, 676, 17, vgrad(C(226, 178, 118), C(196, 146, 88), 660, 716));
capsule(24, 706, 56, 700, 9, solid(C(160, 106, 62)));
capsule(146, 678, 178, 670, 9, solid(C(160, 106, 62)));
// flour sack spilling, right of counter centre-left + scoop
poly([[706, 762], [718, 682], [780, 682], [792, 762]],
  (x, y) => mix(C(238, 222, 192), C(206, 184, 148), clamp01((y - 682) / 80)));
ell(749, 684, 32, 12, solid(C(252, 248, 238)));
ell(749, 726, 22, 17, solid(C(214, 96, 80, 190))); // plain round label patch, no text
puff(698, 766, 30, 110, 31); puff(806, 770, 26, 95, 47);
// scattered flour handprints + dusting on counter
puff(430, 772, 40, 90, 53); puff(590, 776, 34, 80, 59);
for (let i = 0; i < 240; i++)
  circ(hash(i, 31) * W, 752 + hash(31, i) * 52, 1 + hash(i, 7) * 2, solid(C(255, 252, 244, 130)));

// ============================== FLOUR BURST behind hero ==============================
circ(512, 470, 430, solid(C(255, 240, 205, 70)), 160); // warm halo
puff(268, 300, 66, 95, 61); puff(756, 262, 74, 95, 67);
puff(300, 560, 54, 80, 71); puff(730, 580, 58, 80, 73);
puff(512, 128, 60, 70, 79);
for (let i = 0; i < 260; i++) {
  const a = hash(i, 41) * 6.283, d = 190 + hash(41, i) * 300;
  circ(512 + Math.cos(a) * d, 470 + Math.sin(a) * d * 0.92,
    1.5 + hash(i, 9) * 3.4, solid(C(255, 252, 244, 60 + hash(i, 13) * 130)));
}

// ============================== STOOL + ROBOT ==============================
ell(512, 986, 240, 34, solid(C(90, 50, 30, 90)), 0, 26); // ground shadow
// stool legs (one lifted: wobble!)
capsule(428, 912, 392, 1004, 17, vgrad(C(176, 120, 70), C(128, 84, 46), 912, 1004));
capsule(596, 912, 636, 1004, 17, vgrad(C(176, 120, 70), C(128, 84, 46), 912, 1004));
capsule(512, 920, 516, 1006, 15, vgrad(C(160, 108, 62), C(118, 76, 42), 920, 1006));
capsule(404, 972, 624, 972, 9, solid(C(140, 94, 52)));
ell(512, 906, 158, 30, vgrad(C(206, 148, 92), C(160, 108, 62), 876, 936), -2);
ell(512, 898, 158, 26, vgrad(C(232, 178, 118), C(198, 142, 86), 872, 924), -2);
arc(512, 898, 150, 20, 160, 5, solid(C(140, 94, 52, 170)));
// wobble motion arcs
arc(330, 920, 46, 140, 235, 6, solid(C(120, 80, 50, 170)));
arc(330, 920, 72, 150, 225, 6, solid(C(120, 80, 50, 110)));
arc(694, 920, 46, -55, 40, 6, solid(C(120, 80, 50, 170)));

// legs tiptoe: one straight straining, one bent
capsule(466, 828, 458, 880, 21, vgrad(C(120, 170, 176), C(78, 128, 136), 828, 884));
capsule(558, 828, 588, 862, 21, vgrad(C(120, 170, 176), C(78, 128, 136), 828, 884));
capsule(588, 862, 566, 888, 19, solid(C(88, 140, 148)));
// pointed tiptoe feet
ell(452, 892, 34, 15, rgrad(440, 884, 50, C(240, 110, 88), C(198, 76, 60)), -18);
ell(560, 894, 34, 15, rgrad(548, 886, 50, C(240, 110, 88), C(198, 76, 60)), 14);

// body: round teal barrel
ell(512, 762, 148, 112, (x, y) => {
  const t = clamp01((y - 650) / 224);
  const hi = clamp01(1 - Math.hypot(x - 448, y - 706) / 190);
  return mix(mix(C(126, 196, 196), C(52, 124, 132), t), C(255, 255, 255), hi * 0.34);
});
ellArc(512, 762, 140, 104, 30, 150, 7, solid(C(38, 96, 104, 120))); // belly shade rim
// chest light + buttons peeking above apron
circ(512, 692, 17, rgrad(506, 686, 30, C(255, 236, 160), C(240, 178, 64)));
circ(512, 692, 24, solid(C(255, 220, 120, 70)), 18);
// apron
poly([[424, 700], [600, 700], [622, 836], [402, 836]],
  (x, y) => mix(C(255, 252, 244), C(230, 218, 194), clamp01((y - 700) / 136)));
capsule(424, 700, 402, 836, 6, solid(C(210, 194, 166)));
capsule(600, 700, 622, 836, 6, solid(C(210, 194, 166)));
capsule(402, 836, 622, 836, 6, solid(C(210, 194, 166)));
// apron straps + bow
capsule(452, 708, 470, 664, 10, solid(C(250, 246, 234)));
capsule(572, 708, 554, 664, 10, solid(C(250, 246, 234)));
ell(648, 742, 30, 17, solid(C(214, 96, 80)), -28);
ell(648, 776, 30, 17, solid(C(214, 96, 80)), 28);
circ(624, 759, 12, solid(C(188, 76, 62)));
// apron pocket with heart
rrect(512, 806, 52, 36, 12, solid(C(244, 236, 218)));
capsule(460, 776, 564, 776, 6, solid(C(214, 200, 172)));
circ(496, 800, 14, solid(C(222, 92, 84))); circ(528, 800, 14, solid(C(222, 92, 84)));
poly([[484, 806], [540, 806], [512, 840]], solid(C(222, 92, 84)));
// flour handprints on apron (palm + fingers, dusty white)
const handprint = (cx: number, cy: number, s: number, deg: number) => {
  const put = (dx: number, dy: number, rx: number, ry: number) => {
    const [x, y] = rot(cx + dx * s, cy + dy * s, cx, cy, deg);
    // dusty tan shadow under the white flour so the print reads on a white apron
    ell(x + 3, y + 4, (rx + 2.5) * s, (ry + 2.5) * s, solid(C(206, 186, 150, 200)), deg, 3);
    ell(x, y, rx * s, ry * s, solid(C(255, 255, 250, 235)), deg, 3);
  };
  put(0, 8, 17, 19);
  put(-19, -14, 6, 13); put(-7, -20, 6, 15); put(6, -20, 6, 15); put(18, -13, 6, 12);
  put(-26, 4, 6, 11);
};
handprint(448, 756, 0.92, -16);
handprint(584, 742, 0.8, 20);
puff(512, 716, 44, 70, 83);

// arms straining up to the tray (drawn before head so shoulders tuck behind)
const arm = (sx: number, sy: number, ex: number, ey: number, hx: number, hy: number) => {
  capsule(sx, sy, ex, ey, 27, vgrad(C(140, 200, 200), C(84, 146, 152), Math.min(sy, ey), Math.max(sy, ey)));
  capsule(ex, ey, hx, hy, 23, vgrad(C(150, 208, 206), C(92, 154, 160), Math.min(ey, hy), Math.max(ey, hy)));
  circ(ex, ey, 27, rgrad(ex - 8, ey - 8, 48, C(190, 230, 228), C(96, 158, 164))); // elbow joint
  circ(sx, sy, 34, rgrad(sx - 10, sy - 10, 60, C(200, 238, 236), C(84, 146, 152))); // shoulder ball
  arc(sx, sy, 26, 200, 330, 5, solid(C(255, 255, 255, 150)));
};
arm(392, 712, 292, 548, 262, 392);
arm(632, 712, 736, 566, 764, 428);
// strain lines at elbows
for (const [x, y, s] of [[258, 520, -1], [770, 538, 1]] as const)
  for (let i = 0; i < 3; i++)
    capsule(x + s * i * 4, y + i * 22, x + s * (26 + i * 4), y - 8 + i * 22, 5, solid(C(120, 80, 50, 160)));

// head: big cream dome
ell(512, 562, 178, 158, (x, y) => {
  const t = clamp01((y - 404) / 316);
  const hi = clamp01(1 - Math.hypot(x - 438, y - 486) / 260);
  return mix(mix(C(255, 246, 228), C(238, 214, 178), t), C(255, 255, 255), hi * 0.5);
});
// side ear caps (teal headphones-ish)
for (const s of [-1, 1]) {
  circ(512 + s * 172, 576, 42, rgrad(512 + s * 160, 560, 76, C(126, 200, 198), C(56, 128, 136)));
  circ(512 + s * 172, 576, 24, solid(C(240, 178, 84)));
  circ(512 + s * 172, 576, 12, solid(C(214, 96, 80)));
}
// chin / neck shadow (shallow ellipse, hugs the jaw)
ellArc(512, 586, 150, 128, 38, 142, 9, solid(C(216, 186, 146, 110)));
// face: eyes squeezed shut with pride (happy ^ ^ arcs), raised brows
arc(442, 574, 40, 195, 345, 12, solid(C(64, 42, 34)));
arc(582, 574, 40, 195, 345, 12, solid(C(64, 42, 34)));
arc(442, 516, 34, 205, 335, 9, solid(C(120, 84, 58)));
arc(582, 516, 34, 205, 335, 9, solid(C(120, 84, 58)));
// rosy cheek lights
ell(404, 626, 40, 26, solid(C(248, 140, 128, 190)), -8, 12);
ell(620, 626, 40, 26, solid(C(248, 140, 128, 190)), 8, 12);
ell(404, 626, 20, 12, solid(C(252, 168, 150, 200)), -8, 8);
ell(620, 626, 20, 12, solid(C(252, 168, 150, 200)), 8, 8);
// nose bolt + proud open smile with tongue
circ(512, 600, 11, rgrad(508, 596, 20, C(255, 220, 140), C(222, 160, 70)));
ell(512, 652, 46, 34, solid(C(122, 58, 48)));            // open mouth
ell(512, 668, 30, 17, solid(C(240, 122, 124)));          // tongue
arc(512, 640, 48, 25, 155, 8, solid(C(64, 42, 34)));     // smile rim
rrect(512, 630, 24, 7, 4, solid(C(255, 252, 246)));      // top teeth
// flour dust on head: patches, a white "moustache" smudge, speckles
puff(428, 462, 52, 130, 89); puff(612, 478, 44, 115, 97);
puff(512, 428, 40, 100, 101);
ell(470, 618, 30, 11, solid(C(255, 255, 250, 170)), -12, 7);
for (let i = 0; i < 240; i++) {
  const a = hash(i, 51) * 6.283, d = Math.sqrt(hash(51, i));
  circ(512 + Math.cos(a) * d * 168, 562 + Math.sin(a) * d * 148,
    1.2 + hash(i, 17) * 2.6, solid(C(255, 255, 250, 90 + hash(i, 19) * 120)));
}
// (chef hat + antenna are drawn AFTER the tray/loaf so they stay visible,
//  squished comically between head and tray — see below)

// ============================== TRAY + LOPSIDED LOAF (the trophy) ==============================
// tray shadow on head, then tray
ell(512, 430, 240, 30, solid(C(120, 80, 50, 70)), -5, 22);
ell(512, 392, 308, 44, vgrad(C(216, 222, 230), C(140, 150, 162), 348, 436), -5);
ell(512, 384, 288, 36, vgrad(C(238, 242, 246), C(186, 196, 206), 348, 420), -5);

// loaf: union of ellipses — one side ballooned sky-high, other drooping
const loafParts: [number, number, number, number, number][] = [
  // cx, cy, rx, ry, rotDeg
  [430, 238, 196, 158, -14],   // ballooned left dome
  [612, 292, 168, 104, 10],    // droopy right lobe, sagging low
  [512, 316, 210, 92, -4],     // base belly
  [356, 300, 96, 96, 0],       // left cheek
  [700, 336, 78, 62, 18],      // little droop tip hanging over tray edge
  [452, 150, 104, 84, -20],    // top-knot swell
];
const loafSdf = (x: number, y: number) => {
  let d = 1e9;
  for (const [cx, cy, rx, ry, deg] of loafParts) {
    const [lx, ly] = rot(x, y, cx, cy, deg);
    d = Math.min(d, (Math.hypot((lx - cx) / rx, (ly - cy) / ry) - 1) * Math.min(rx, ry));
  }
  return d;
};
paint(190, 40, 850, 440, loafSdf, (x, y) => {
  const t = clamp01((y - 70) / 330);                       // golden top -> deep crust base
  let c = mix(C(240, 178, 96), C(168, 96, 44), Math.pow(t, 1.25));
  const hi = clamp01(1 - Math.hypot(x - 420, y - 170) / 300); // warm highlight on balloon
  c = mix(c, C(255, 220, 150), hi * 0.45);
  const toast = hash(Math.floor(x / 15), Math.floor(y / 15)); // crust speckle
  if (toast > 0.9) c = mix(c, C(128, 68, 30), 0.18);
  if (toast < 0.06) c = mix(c, C(252, 226, 170), 0.15);
  const flour = clamp01(1 - Math.hypot(x - 500, y - 130) / 260) *
    (0.35 + 0.65 * hash(Math.floor(x / 13), Math.floor(y / 13)));
  c = mix(c, C(255, 250, 238), flour * 0.5);                  // flour dusting on top
  return c;
});
// crust rim shading along lower edge
paint(190, 40, 850, 440, (x, y) => Math.abs(loafSdf(x, y) + 7) - 7,
  solid(C(120, 62, 28, 90)), 9);
// score marks: pale slashes curving over the balloon, with shadow lip
const score = (pts: [number, number][], w: number) => {
  bezier(pts.map(([x, y]) => [x + 5, y + 8] as [number, number]), w, solid(C(140, 76, 34, 170)), 4);
  bezier(pts, w, (x, y) => mix(C(255, 244, 216), C(244, 214, 160), clamp01((y - 90) / 260)), 3);
};
score([[330, 196], [420, 138], [528, 128]], 17);
score([[322, 272], [430, 214], [548, 210]], 15);
score([[368, 344], [472, 292], [584, 292]], 13);
score([[606, 262], [678, 246], [736, 276]], 11); // one wonky slash on the droop
// flour burst puffs around loaf + falling dust
puff(262, 196, 48, 110, 103); puff(782, 330, 44, 105, 107); puff(664, 128, 40, 85, 109);
for (let i = 0; i < 180; i++) {
  const x = 230 + hash(i, 61) * 580, y = 60 + hash(61, i) * 360;
  circ(x, y, 1.2 + hash(i, 23) * 2.8, solid(C(255, 252, 244, 70 + hash(i, 29) * 140)));
}
// chef hat askew, slipping off the left of the dome, squished under the tray
{
  const hx = 356, hy = 478, deg = -32;
  const at = (dx: number, dy: number) => rot(hx + dx, hy + dy, hx, hy, deg);
  for (const [dx, dy, r] of [[-54, -34, 42], [-4, -58, 52], [48, -32, 40], [-26, -16, 38], [26, -14, 36]] as const) {
    const [x, y] = at(dx, dy);
    circ(x, y, r, rgrad(x - r * 0.3, y - r * 0.35, r * 1.9, C(255, 255, 252), C(222, 210, 188)));
  }
  const [bx, by] = at(0, 10);
  rrect(bx, by, 80, 26, 12, vgrad(C(255, 255, 250), C(224, 212, 190), by - 26, by + 26), deg);
  const [fx, fy] = at(-32, 6);
  ell(fx, fy, 26, 13, solid(C(238, 220, 190, 200)), deg, 6); // flour smudge on band
  ellArc(bx, by, 72, 20, 15, 165, 4, solid(C(206, 192, 166, 170)));
  // pleat seams in the crown so the hat reads as a hat, not a flour blob
  for (const dx of [-38, 0, 38]) {
    const [px1, py1] = at(dx, -66), [px2, py2] = at(dx * 1.25, -12);
    capsule(px1, py1, px2, py2, 3.5, solid(C(196, 178, 148, 195)));
  }
}
// antenna bent sideways with effort, glowing bulb peeking right of the dome
bezier([[636, 452], [706, 444], [736, 486]], 8, solid(C(96, 158, 164)));
circ(740, 498, 20, rgrad(732, 490, 38, C(255, 240, 170), C(240, 178, 64)));
circ(740, 498, 36, solid(C(255, 220, 120, 70)), 24);
sparkle(762, 472, 16, C(255, 236, 170, 190));
// tray front lip over loaf base (shallow ellipse following the tray)
ellArc(512, 386, 300, 42, 12, 168, 11, vgrad(C(226, 232, 240), C(150, 160, 172), 386, 436));
// hands gripping tray edges: teal cuff, cream palm under tray, fingers curled over top
for (const [hx, hy, s] of [[248, 384, -1], [778, 430, 1]] as const) {
  circ(hx - s * 6, hy + 30, 25, rgrad(hx - s * 14, hy + 20, 48, C(150, 208, 206), C(72, 134, 142))); // cuff
  circ(hx, hy, 33, rgrad(hx - 10, hy - 12, 62, C(255, 248, 232), C(226, 198, 160))); // palm
  for (let i = 0; i < 4; i++) { // fingers over the tray rim, outlined so they read
    capsule(hx + s * (2 + i * 14), hy - 34, hx + s * (6 + i * 14), hy - 6, 10,
      solid(C(206, 176, 138)));
    capsule(hx + s * (2 + i * 14), hy - 34, hx + s * (6 + i * 14), hy - 6, 7.5,
      solid(C(255, 246, 228)));
  }
  puff(hx, hy + 4, 22, 80, hx); // floury hands
}
// steam curls rising off the loaf
const steam = (x: number, y: number, s: number) => {
  bezier([[x, y], [x - 26 * s, y - 44], [x + 24 * s, y - 84], [x - 8 * s, y - 128]],
    8, solid(C(255, 255, 255, 88)), 14);
  bezier([[x, y], [x - 26 * s, y - 44], [x + 24 * s, y - 84], [x - 8 * s, y - 128]],
    4, solid(C(255, 255, 255, 120)), 8);
};
steam(430, 96, 1); steam(560, 82, -1); steam(668, 196, 1);
// sparkles of triumph
sparkle(232, 128, 26, C(255, 214, 92, 230));
sparkle(806, 150, 30, C(255, 214, 92, 230));
sparkle(748, 470, 20, C(255, 226, 140, 210));
sparkle(272, 478, 18, C(255, 226, 140, 210));
sparkle(512, 52, 20, C(255, 230, 150, 220));

// foreground flour puffs at stool base + dust motes in light
puff(356, 968, 52, 95, 113); puff(676, 976, 46, 90, 127);
for (let i = 0; i < 160; i++)
  circ(hash(i, 71) * W, hash(71, i) * H, 1 + hash(i, 37) * 2.2,
    solid(C(255, 248, 230, 40 + hash(i, 39) * 80)));

// vignette + painterly grain (deterministic)
for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
  const i = (y * W + x) * 4;
  const d = Math.hypot(x - 512, y - 500) / 760;
  const v = 1 - 0.2 * clamp01((d - 0.55) / 0.6) ** 2;
  const g = Math.round((hash(x >> 1, y >> 1) - 0.5) * 6); // soft 2px grain, compresses well
  // gentle posterize (step 4): painterly bands, much smaller PNG, no visible loss
  px[i] = Math.round((px[i] * v + g) / 4) * 4;
  px[i + 1] = Math.round((px[i + 1] * v + g) / 4) * 4;
  px[i + 2] = Math.round((px[i + 2] * v + g) / 4) * 4;
}

// ============================== PNG ENCODER ==============================
const crcTable = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  crcTable[n] = c;
}
const crc32 = (buf: Uint8Array) => {
  let c = -1;
  for (let i = 0; i < buf.length; i++) c = crcTable[(c ^ buf[i]) & 255] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
};
function chunk(type: string, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out.subarray(4, 8 + data.length)));
  return out;
}
const raw = new Uint8Array(H * (1 + W * 3)); // RGB: image is fully opaque
const paeth = (a: number, b: number, c: number) => {
  const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
};
for (let y = 0; y < H; y++) {
  // pick Sub / Up / Paeth per row by smallest sum of |signed filtered byte|
  let bestType = 1, bestScore = Infinity;
  const cand = [new Uint8Array(W * 3), new Uint8Array(W * 3), new Uint8Array(W * 3)];
  const scores = [0, 0, 0];
  for (let x = 0; x < W; x++) {
    const i = (y * W + x) * 4;
    for (let k = 0; k < 3; k++) {
      const v = px[i + k];
      const left = x ? px[i - 4 + k] : 0;
      const up = y ? px[i - W * 4 + k] : 0;
      const upLeft = x && y ? px[i - W * 4 - 4 + k] : 0;
      const f = [(v - left) & 255, (v - up) & 255, (v - paeth(left, up, upLeft)) & 255];
      for (let t = 0; t < 3; t++) {
        cand[t][x * 3 + k] = f[t];
        scores[t] += f[t] < 128 ? f[t] : 256 - f[t];
      }
    }
  }
  for (let t = 0; t < 3; t++) if (scores[t] < bestScore) { bestScore = scores[t]; bestType = t + 1; }
  const ro = y * (1 + W * 3);
  raw[ro] = bestType === 3 ? 4 : bestType; // 1=Sub, 2=Up, 4=Paeth
  raw.set(cand[bestType - 1], ro + 1);
}
const ihdr = new Uint8Array(13);
{
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, W); dv.setUint32(4, H);
  ihdr[8] = 8; ihdr[9] = 2; // 8-bit RGB
}
const png = Buffer.concat([
  Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]),
  chunk("IHDR", ihdr),
  chunk("IDAT", deflateSync(raw, { level: 9 })),
  chunk("IEND", new Uint8Array(0)),
]);
const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? "/output";
mkdirSync(outDir, { recursive: true });
writeFileSync(join(outDir, "entry.png"), png);
console.log(`entry.png ${W}x${H} ${png.length} bytes -> ${join(outDir, "entry.png")}`);
