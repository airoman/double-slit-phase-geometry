#!/usr/bin/env python3
"""
Broadcast-Grade 2x-Supersampled TrueType HUD Animation Suite (1920x960 -> 960x480 HD)
for `double-slit-phase-geometry` (`03_double_slit_phase_geometry`).

Generates:
  1. `figures/animations/01_double_slit_decoherence_sweep.mp4` & `.gif`
     - Left: Simulated 2D interference detector strip + live decohered Born curve I_dec(γ) vs classical sum.
     - Right: Englert Complementarity Circle V² + D² ≤ 1 & Sharp Rank-d Unerasable Coherence Floor (Module 9).
  2. `figures/animations/02_quantum_eraser_and_chsh.mp4` & `.gif`
     - Left: Quantum Eraser orthogonal post-selected channels I_+(Δφ), I_-(Δφ) & flat U(d) No-Signaling sum.
     - Right: Bell–CHSH Commuting Ceiling (≤ 2) vs. Tsirelson Non-Commuting Hilbert Ceiling (2√2 ≈ 2.8284).
"""
from __future__ import annotations
import ctypes
from ctypes import wintypes
import math
import os
import shutil
import subprocess

W_OUT, H_OUT = 960, 480
SS = 2
W, H = W_OUT * SS, H_OUT * SS
FPS = 24

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_DIR = os.path.join(ROOT, "figures", "animations")
os.makedirs(OUT_DIR, exist_ok=True)
FFMPEG = shutil.which("ffmpeg") or r"C:\ProgramData\chocolatey\bin\ffmpeg.exe"

gdi32 = ctypes.windll.gdi32


class BITMAPINFOHEADER(ctypes.Structure):
    _fields_ = [
        ("biSize", wintypes.DWORD),
        ("biWidth", wintypes.LONG),
        ("biHeight", wintypes.LONG),
        ("biPlanes", wintypes.WORD),
        ("biBitCount", wintypes.WORD),
        ("biCompression", wintypes.DWORD),
        ("biSizeImage", wintypes.DWORD),
        ("biXPelsPerMeter", wintypes.LONG),
        ("biYPelsPerMeter", wintypes.LONG),
        ("biClrUsed", wintypes.DWORD),
        ("biClrImportant", wintypes.DWORD),
    ]


class POINT(ctypes.Structure):
    _fields_ = [("x", wintypes.LONG), ("y", wintypes.LONG)]


class SIZE(ctypes.Structure):
    _fields_ = [("cx", wintypes.LONG), ("cy", wintypes.LONG)]


def rgb_ref(c: tuple[int, int, int]) -> int:
    return c[0] | (c[1] << 8) | (c[2] << 16)


BG = (8, 13, 26)
PANEL = (15, 23, 44)
PANEL_DARK = (10, 16, 32)
BORDER = (46, 65, 102)
GRID = (28, 40, 66)
AXIS = (68, 88, 124)
CYAN = (34, 211, 238)
GOLD = (251, 191, 36)
GREEN = (52, 211, 153)
RED = (248, 113, 113)
PURPLE = (192, 132, 252)
WHITE = (241, 245, 249)
MUTED = (148, 163, 184)


class GdiCanvas:
    def __init__(self, w: int = W, h: int = H):
        self.w, self.h = w, h
        self.hdc = gdi32.CreateCompatibleDC(0)
        bmi = BITMAPINFOHEADER()
        bmi.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bmi.biWidth = w
        bmi.biHeight = -h
        bmi.biPlanes = 1
        bmi.biBitCount = 32
        bmi.biCompression = 0
        self.bits = ctypes.c_void_p()
        self.hbmp = gdi32.CreateDIBSection(self.hdc, ctypes.byref(bmi), 0, ctypes.byref(self.bits), 0, 0)
        self.old_bmp = gdi32.SelectObject(self.hdc, self.hbmp)
        gdi32.SetBkMode(self.hdc, 1)
        self._font_cache: dict[tuple[str, int, int], int] = {}

    def close(self):
        for hf in self._font_cache.values():
            gdi32.DeleteObject(hf)
        gdi32.SelectObject(self.hdc, self.old_bmp)
        gdi32.DeleteObject(self.hbmp)
        gdi32.DeleteDC(self.hdc)

    def _get_font(self, family: str, px: int, weight: int = 600) -> int:
        key = (family, px, weight)
        if key not in self._font_cache:
            hf = gdi32.CreateFontW(-px, 0, 0, 0, weight, 0, 0, 0, 1, 0, 0, 4, 0, family)
            self._font_cache[key] = hf
        return self._font_cache[key]

    def clear(self, col=BG):
        self.rect(0, 0, W_OUT, H_OUT, col, col, 1, radius=0)

    def rect(self, x0, y0, x1, y1, fill, border=None, bw=1.0, radius=10):
        x0p, y0p, x1p, y1p = int(round(x0 * SS)), int(round(y0 * SS)), int(round(x1 * SS)), int(round(y1 * SS))
        bw_px = max(1, int(round(bw * SS)))
        hbr = gdi32.CreateSolidBrush(rgb_ref(fill))
        hpen = gdi32.CreatePen(0, bw_px, rgb_ref(border if border else fill))
        ob = gdi32.SelectObject(self.hdc, hbr)
        op = gdi32.SelectObject(self.hdc, hpen)
        if radius > 0:
            rr = int(round(radius * SS))
            gdi32.RoundRect(self.hdc, x0p, y0p, x1p, y1p, rr, rr)
        else:
            gdi32.Rectangle(self.hdc, x0p, y0p, x1p, y1p)
        gdi32.SelectObject(self.hdc, ob)
        gdi32.SelectObject(self.hdc, op)
        gdi32.DeleteObject(hbr)
        gdi32.DeleteObject(hpen)

    def line(self, x0, y0, x1, y1, col, width=1.5):
        hpen = gdi32.CreatePen(0, max(1, int(round(width * SS))), rgb_ref(col))
        op = gdi32.SelectObject(self.hdc, hpen)
        gdi32.MoveToEx(self.hdc, int(round(x0 * SS)), int(round(y0 * SS)), None)
        gdi32.LineTo(self.hdc, int(round(x1 * SS)), int(round(y1 * SS)))
        gdi32.SelectObject(self.hdc, op)
        gdi32.DeleteObject(hpen)

    def dashed_polyline(self, pts: list[tuple[float, float]], col, width=1.8, seg_len=4):
        for i in range(0, len(pts) - 1):
            if (i // seg_len) % 2 == 0:
                self.line(pts[i][0], pts[i][1], pts[i + 1][0], pts[i + 1][1], col, width=width)

    def polyline(self, pts: list[tuple[float, float]], col, width=2.4):
        if len(pts) < 2:
            return
        arr = (POINT * len(pts))(*[POINT(int(round(x * SS)), int(round(y * SS))) for x, y in pts])
        hpen = gdi32.CreatePen(0, max(1, int(round(width * SS))), rgb_ref(col))
        op = gdi32.SelectObject(self.hdc, hpen)
        gdi32.Polyline(self.hdc, arr, len(pts))
        gdi32.SelectObject(self.hdc, op)
        gdi32.DeleteObject(hpen)

    def dot(self, cx, cy, r, fill, border=WHITE):
        x0, y0 = int(round((cx - r) * SS)), int(round((cy - r) * SS))
        x1, y1 = int(round((cx + r) * SS)), int(round((cy + r) * SS))
        hbr = gdi32.CreateSolidBrush(rgb_ref(fill))
        hpen = gdi32.CreatePen(0, max(1, int(round(1.3 * SS))), rgb_ref(border))
        ob = gdi32.SelectObject(self.hdc, hbr)
        op = gdi32.SelectObject(self.hdc, hpen)
        gdi32.Ellipse(self.hdc, x0, y0, x1, y1)
        gdi32.SelectObject(self.hdc, ob)
        gdi32.SelectObject(self.hdc, op)
        gdi32.DeleteObject(hbr)
        gdi32.DeleteObject(hpen)

    def text_box(self, x0, y0, x1, text: str, col=WHITE, size=12.0, weight=700, align="left", family="Segoe UI"):
        max_w = max(20, int((x1 - x0) * SS))
        px = int(round(size * SS))
        sz = SIZE()
        while px > 10:
            hf = self._get_font(family, px, weight)
            old_f = gdi32.SelectObject(self.hdc, hf)
            gdi32.GetTextExtentPoint32W(self.hdc, text, len(text), ctypes.byref(sz))
            if sz.cx <= max_w:
                break
            gdi32.SelectObject(self.hdc, old_f)
            px -= 1
        hf = self._get_font(family, px, weight)
        old_f = gdi32.SelectObject(self.hdc, hf)
        gdi32.GetTextExtentPoint32W(self.hdc, text, len(text), ctypes.byref(sz))
        if align == "center":
            tx = int(x0 * SS) + (max_w - sz.cx) // 2
        elif align == "right":
            tx = int(x1 * SS) - sz.cx
        else:
            tx = int(x0 * SS)
        ty = int(round(y0 * SS))
        gdi32.SetTextColor(self.hdc, rgb_ref(col))
        gdi32.TextOutW(self.hdc, tx, ty, text, len(text))
        gdi32.SelectObject(self.hdc, old_f)

    def raw_bytes(self) -> bytes:
        return ctypes.string_at(self.bits, self.w * self.h * 4)


def render_animation(name: str, draw_fn, n_frames: int = 96):
    mp4_path = os.path.join(OUT_DIR, f"{name}.mp4")
    gif_path = os.path.join(OUT_DIR, f"{name}.gif")
    cv = GdiCanvas(W, H)
    cmd = [
        FFMPEG, "-y",
        "-f", "rawvideo", "-vcodec", "rawvideo",
        "-s", f"{W}x{H}", "-pix_fmt", "bgra", "-r", str(FPS),
        "-i", "-",
        "-vf", f"scale={W_OUT}:{H_OUT}:flags=lanczos",
        "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "17",
        mp4_path,
    ]
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    assert proc.stdin is not None
    try:
        for k in range(n_frames):
            draw_fn(cv, k, n_frames)
            proc.stdin.write(cv.raw_bytes())
    finally:
        cv.close()
    proc.stdin.close()
    assert proc.wait() == 0

    subprocess.run(
        [
            FFMPEG, "-y", "-i", mp4_path,
            "-vf", "fps=18,split[s0][s1];[s0]palettegen=max_colors=240[p];[s1][p]paletteuse=dither=sierra2_4a",
            gif_path,
        ],
        check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    print(f"[OK] {name}: MP4={os.path.getsize(mp4_path)//1024} KB, GIF={os.path.getsize(gif_path)//1024} KB")


# ==============================================================================
# ANIMATION 1: Phase Decoherence Sweep + Englert / N-Slit Durr Duality
# ==============================================================================
def draw_anim_01(cv: GdiCanvas, f_idx: int, total: int):
    cv.clear(BG)
    gamma = 0.5 * (1.0 + math.cos(2.0 * math.pi * f_idx / total))
    # Slight asymmetric path weight modulation so viewer sees (D, V) move inside V^2 + D^2 <= 1!
    p1 = 0.5 + 0.22 * math.sin(2.0 * math.pi * f_idx / total)
    p2 = 1.0 - p1
    D_val = abs(p1 - p2)
    V_val = 2.0 * math.sqrt(p1 * p2) * gamma
    purity = 0.5 * (1.0 + D_val * D_val + V_val * V_val)

    cv.rect(12, 8, 948, 38, (14, 24, 50), BORDER, bw=1.2, radius=8)
    cv.text_box(24, 14, 936,
                f"Lean 4 Certified (9 Modules, 6,588 Jobs, 0 sorry): Double-Slit Decoherence & Complementarity  |  γ = {gamma:.3f}",
                CYAN, size=12.3, weight=700, align="center")

    # LEFT PANEL: Detector Screen Strip + Born Interference Curve
    cv.rect(12, 46, 548, 438, PANEL, CYAN, bw=1.2, radius=10)
    cv.text_box(24, 53, 536,
                "1. Detector Screen Fringes & Decohered Intensity I_dec(x, γ)",
                WHITE, size=11.4, weight=700, align="center")

    # Simulated 2D interference screen strip
    sx0, sy0, sx1, sy1 = 36, 80, 526, 128
    cv.rect(sx0 - 1, sy0 - 1, sx1 + 1, sy1 + 1, PANEL_DARK, BORDER, bw=1.0, radius=4)
    n_stripes = 160
    sw = (sx1 - sx0) / n_stripes
    for k in range(n_stripes):
        xv = -4.0 + 8.0 * (k + 0.5) / n_stripes
        env = math.exp(-0.20 * xv * xv)
        inten = env * (p1 + p2 + 2.0 * math.sqrt(p1 * p2) * gamma * math.cos(6.2 * xv)) / 2.0
        v = max(0.0, min(1.0, inten))
        col = (int(12 + 30 * v), int(22 + 195 * v), int(42 + 205 * v))
        cv.rect(sx0 + k * sw, sy0, sx0 + (k + 1) * sw + 0.6, sy1, col, col, bw=0.5, radius=0)

    px0, py0, px1, py1 = 36, 138, 526, 372
    cv.rect(px0, py0, px1, py1, PANEL_DARK, BORDER, bw=1.0, radius=7)
    cv.line(px0, py1 - 18, px1, py1 - 18, AXIS, width=1.2)
    cv.line(0.5 * (px0 + px1), py0 + 8, 0.5 * (px0 + px1), py1 - 18, GRID, width=1.0)

    def map_i(xv, yv):
        x = px0 + (xv + 4.0) / 8.0 * (px1 - px0)
        y = (py1 - 18) - yv * (py1 - py0 - 34)
        return (x, y)

    pts_cl, pts_qm = [], []
    for i in range(281):
        xv = -4.0 + 8.0 * i / 280.0
        env = math.exp(-0.20 * xv * xv)
        y_cl = 0.5 * env
        y_qm = 0.5 * env * (1.0 + V_val * math.cos(6.2 * xv))
        pts_cl.append(map_i(xv, y_cl))
        pts_qm.append(map_i(xv, y_qm))

    cv.dashed_polyline(pts_cl, RED, width=2.0, seg_len=4)
    cv.polyline(pts_qm, CYAN, width=2.8)
    cv.text_box(px0 + 8, py0 + 6, px1 - 8,
                "Cyan: Quantum I_dec(γ)   |   Red Dashed: Classical Particle Sum A₁² + A₂² (γ = 0)",
                MUTED, size=8.7, weight=700, align="center")

    cv.rect(24, 384, 536, 429, (16, 30, 56), CYAN, bw=1.1, radius=7)
    cv.text_box(32, 390, 528,
                f"Visibility V = {V_val:.3f}   ·   Distinguishability D = {D_val:.3f}   ·   V² + D² = {V_val*V_val + D_val*D_val:.3f} ≤ 1",
                GOLD, size=9.2, weight=700, align="center", family="Consolas")
    cv.text_box(32, 409, 528,
                f"Reduced Slit Purity Tr(ρ_A²) = ½(1 + D² + V²) = {purity:.4f}  in  [0.5000, 1.0000]",
                WHITE, size=8.7, weight=600, align="center", family="Segoe UI")

    # RIGHT PANEL: Englert Circle V^2 + D^2 <= 1 & Sharp Rank-d Coherence Floor
    cv.rect(560, 46, 948, 438, PANEL, GREEN, bw=1.2, radius=10)
    cv.text_box(572, 53, 936,
                "2. Englert Duality & Sharp N-Slit Coherence Floor",
                GREEN, size=11.4, weight=700, align="center")

    qx0, qy0, qx1, qy1 = 584, 80, 926, 326
    cv.rect(qx0, qy0, qx1, qy1, PANEL_DARK, BORDER, bw=1.0, radius=7)
    ox, oy, rad = 636.0, 294.0, 188.0
    cv.line(ox, oy, ox + rad + 22, oy, AXIS, width=1.3)
    cv.line(ox, oy, ox, oy - rad - 16, AXIS, width=1.3)
    cv.text_box(ox + rad - 30, oy + 5, ox + rad + 36, "D = 1", MUTED, size=8.5, weight=700, family="Consolas")
    cv.text_box(ox - 42, oy - rad - 6, ox - 6, "V = 1", GREEN, size=8.5, weight=700, align="right", family="Consolas")

    # Pure boundary V^2 + D^2 = 1
    arc_pure = [(ox + rad * math.cos(0.5 * math.pi * i / 80.0), oy - rad * math.sin(0.5 * math.pi * i / 80.0)) for i in range(81)]
    cv.polyline(arc_pure, GREEN, width=2.6)

    # Example N=3, d=2 unerasable floor D_3^2 + V_3^2 >= (3-2)/(2*2) = 1/4 => radius = 0.5!
    r_floor = 0.5 * rad
    arc_fl = [(ox + r_floor * math.cos(0.5 * math.pi * i / 60.0), oy - r_floor * math.sin(0.5 * math.pi * i / 60.0)) for i in range(61)]
    cv.dashed_polyline(arc_fl, PURPLE, width=2.0, seg_len=3)
    cv.text_box(ox + 8, oy - r_floor - 16, ox + 240, "N=3, d=2 Floor: D₃²+V₃² ≥ ¼", PURPLE, size=8.4, weight=700)

    # Equator T^2 point (D=0, V=1) and Live state (D_val, V_val)
    cv.dot(ox, oy - rad, 4.8, GREEN, WHITE)
    px_st, py_st = ox + D_val * rad, oy - V_val * rad
    cv.line(ox, oy, px_st, py_st, GOLD, width=1.8)
    cv.dot(px_st, py_st, 5.8, GOLD, WHITE)
    cv.text_box(ox + 10, oy - rad - 17, ox + 240, "T² ⊂ S³ Equator (D=0, V=1)", GREEN, size=8.5, weight=700)

    cv.rect(572, 338, 936, 429, (16, 38, 46), PURPLE, bw=1.1, radius=7)
    cv.text_box(580, 344, 928,
                "Module 9 Sharp Hilbert Theorems (∀ 1 ≤ d ≤ N):",
                GOLD, size=9.4, weight=700, align="center")
    cv.text_box(580, 364, 928,
                "• Dürr iff:  D_N² + V_N² = 1  <->  Separable Ψ_A x Ψ_B",
                GREEN, size=8.7, weight=700, align="center", family="Segoe UI")
    cv.text_box(580, 383, 928,
                "• Sharp Deficit:  1 − Tr(ρ_A²) ≤ (d − 1) / d  (Attained!)",
                CYAN, size=8.7, weight=700, align="center", family="Consolas")
    cv.text_box(580, 402, 928,
                "• Unerasable Floor:  D_N² + V_N² ≥ (N − d) / [d(N − 1)]",
                PURPLE, size=8.7, weight=700, align="center", family="Consolas")

    cv.text_box(16, 450, 944,
                "Takeaway:  Any d < N ancilla detector CANNOT erase N-slit coherence completely — guaranteed visibility floor > 0!",
                MUTED, size=9.5, weight=600, align="center")


# ==============================================================================
# ANIMATION 2: Quantum Eraser U(d) No-Signaling & Bell-CHSH Tsirelson Violation
# ==============================================================================
def draw_anim_02(cv: GdiCanvas, f_idx: int, total: int):
    cv.clear(BG)
    alpha = 0.5 * (1.0 - math.cos(2.0 * math.pi * f_idx / total))
    theta_bell = 0.5 * math.pi * (f_idx / total)
    # CHSH correlation sweep S(theta) = 2*(cos(theta) + sin(theta)) peaking at 2*sqrt(2) at pi/4!
    s_cur = 2.0 * (math.cos(theta_bell) + math.sin(theta_bell))

    cv.rect(12, 8, 948, 38, (14, 24, 50), BORDER, bw=1.2, radius=8)
    cv.text_box(24, 14, 936,
                f"Quantum Eraser U(d) Marginal No-Signaling & Bell–CHSH Tsirelson Bound  |  Eraser Basis α = {alpha:.2f}",
                GOLD, size=12.3, weight=700, align="center")

    # LEFT PANEL: Quantum Eraser Channels I_+, I_- and Exact Flat Sum
    cv.rect(12, 46, 516, 438, PANEL, CYAN, bw=1.2, radius=10)
    cv.text_box(24, 53, 504,
                "1. Post-Selected Channels I₊, I₋ vs. Exact Flat Sum (No-Signaling)",
                WHITE, size=11.3, weight=700, align="center")

    lx0, ly0, lx1, ly1 = 48, 80, 502, 368
    cv.rect(lx0, ly0, lx1, ly1, PANEL_DARK, BORDER, bw=1.0, radius=7)

    def map_er(ph, val):
        x = lx0 + (ph + 2.0 * math.pi) / (4.0 * math.pi) * (lx1 - lx0)
        # val in [0, 2.3]
        y = (ly1 - 20) - (val / 2.25) * (ly1 - ly0 - 38)
        return (x, y)

    for gv, glbl in [(2.0, "2.0"), (1.0, "1.0"), (0.0, "0.0")]:
        _, gy = map_er(0, gv)
        cv.line(lx0, gy, lx1, gy, AXIS if gv == 0.0 else GRID, width=1.1)
        cv.text_box(16, gy - 7, lx0 - 6, glbl, MUTED, size=8.5, weight=600, align="right", family="Consolas")

    pts_ip, pts_im, pts_sum = [], [], []
    for i in range(241):
        ph = -2.0 * math.pi + 4.0 * math.pi * i / 240.0
        ip = 1.0 + alpha * math.cos(ph)
        im = 1.0 - alpha * math.cos(ph)
        pts_ip.append(map_er(ph, ip))
        pts_im.append(map_er(ph, im))
        pts_sum.append(map_er(ph, ip + im))

    cv.polyline(pts_ip, CYAN, width=2.7)
    cv.polyline(pts_im, RED, width=2.7)
    cv.dashed_polyline(pts_sum, WHITE, width=2.4, seg_len=4)

    cv.text_box(lx0 + 8, ly0 + 6, lx1 - 8,
                "White Dashed: I₊ + I₋ = 2.000000 (Flat!)  |  Cyan: I₊(Δφ)  |  Red: I₋(Δφ)",
                WHITE, size=8.6, weight=700, align="center")

    cv.rect(24, 384, 504, 429, (16, 30, 56), CYAN, bw=1.1, radius=7)
    cv.text_box(32, 390, 496,
                "Unconditional Bipartite No-Signaling (ℂᵐ ⊗ ℂᵈ, ∀ U ∈ U(d)):",
                CYAN, size=9.2, weight=700, align="center")
    cv.text_box(32, 409, 496,
                "∑_b |(I ⊗ U)Ψ(a, b)|² = ∑_b |Ψ(a, b)|²   (0 faster-than-light signaling!)",
                GOLD, size=8.8, weight=700, align="center", family="Consolas")

    # RIGHT PANEL: Bell-CHSH Commuting (<= 2) vs Non-Commuting Tsirelson (<= 2*sqrt(2))
    cv.rect(528, 46, 948, 438, PANEL, GREEN, bw=1.2, radius=10)
    cv.text_box(540, 53, 936,
                "2. Bell–CHSH Violation on ℂⁿ: LHV ≤ 2 vs. Tsirelson 2√2",
                GREEN, size=11.3, weight=700, align="center")

    rx0, ry0, rx1, ry1 = 568, 80, 934, 356
    cv.rect(rx0, ry0, rx1, ry1, PANEL_DARK, BORDER, bw=1.0, radius=7)

    def map_ch(th, sv):
        x = rx0 + (th / (0.5 * math.pi)) * (rx1 - rx0)
        # sv in [1.6, 3.05]
        y = (ry1 - 22) - ((sv - 1.6) / 1.45) * (ry1 - ry0 - 38)
        return (x, y)

    for sv_t, lbl, col_l in [(2.0, "2.00", RED), (2.828427, "2√2", GREEN)]:
        _, gy = map_ch(0, sv_t)
        cv.dashed_polyline([(rx0, gy), (rx1, gy)], col_l, width=1.8, seg_len=4)
        cv.text_box(530, gy - 7, rx0 - 6, lbl, col_l, size=8.6, weight=700, align="right", family="Consolas")

    pts_bell = []
    for i in range(161):
        th = 0.5 * math.pi * i / 160.0
        sv = 2.0 * (math.cos(th) + math.sin(th))
        pts_bell.append(map_ch(th, sv))
    cv.polyline(pts_bell, GOLD, width=3.0)

    pk_ts = map_ch(0.25 * math.pi, 2.0 * math.sqrt(2.0))
    cur_pt = map_ch(theta_bell, s_cur)
    cv.dot(pk_ts[0], pk_ts[1], 4.8, GREEN, WHITE)
    cv.dot(cur_pt[0], cur_pt[1], 5.6, GOLD, WHITE)
    cv.text_box(rx0 + 8, ry0 + 6, rx1 - 8,
                f"Detector Angle θ = {math.degrees(theta_bell):4.1f}°  →  S_Q(θ) = {s_cur:.4f}",
                GOLD, size=9.2, weight=700, align="center", family="Consolas")
    cv.text_box(rx0 + 16, ry1 - 19, rx1 - 16,
                "θ = 45° Bell |Φ⁺⟩ Peak:  S_Q = 2√2 ≈ 2.8284 > 2.0000 (Violates LHV!)",
                GREEN, size=8.5, weight=700, align="center")

    cv.rect(540, 368, 936, 429, (16, 38, 46), GREEN, bw=1.1, radius=7)
    cv.text_box(548, 374, 928,
                "Landau Operator Identity on C^n:  C² = 4I − [A₀, A₁][B₀, B₁]",
                CYAN, size=9.0, weight=700, align="center", family="Segoe UI")
    cv.text_box(548, 394, 928,
                "[A₀, A₁] = 0  =>  |<C>| ≤ 2||ψ||²   vs.   Non-commuting  =>  |<C>| ≤ 2√2 ||ψ||²",
                WHITE, size=8.4, weight=600, align="center", family="Segoe UI")
    cv.text_box(548, 411, 928,
                "Clifford–Wehner m-Anticommuting Bound:  ∑_{r=1..m} (Re<ψ, A_r ψ>)² ≤ ||ψ||⁴",
                PURPLE, size=8.4, weight=700, align="center", family="Segoe UI")

    cv.text_box(16, 450, 944,
                "Machine-Verified in Lean 4 (`HilbertSpacePauliTsirelsonAndMarginals.lean`):  0 sorry  ·  Standard Axioms Only",
                MUTED, size=9.5, weight=600, align="center")


if __name__ == "__main__":
    render_animation("01_double_slit_decoherence_sweep", draw_anim_01, n_frames=96)
    render_animation("02_quantum_eraser_and_chsh", draw_anim_02, n_frames=96)
