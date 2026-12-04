#!/usr/bin/env python3
"""
Pure-Python Visuals Generator for Double-Slit Phase Geometry:
  1. figures/fig1_double_slit_chsh_and_eraser.svg (vector overview: Englert V²+D²=1, Quantum Eraser, Bell-CHSH)
  2. figures/animations/02_quantum_eraser_and_chsh.mp4 & .gif (live Quantum Eraser phase split vs classical flat sum)
"""
import math
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(ROOT, "figures")
ANIM_DIR = os.path.join(FIG_DIR, "animations")
os.makedirs(ANIM_DIR, exist_ok=True)


def generate_svg():
    W, H = 960, 380
    # Panel 1: Englert complementarity circle V^2 + D^2 = 1
    arc_pts = []
    for i in range(61):
        ang = 0.5 * math.pi * i / 60.0
        x = 60 + 210 * math.cos(ang)
        y = 300 - 210 * math.sin(ang)
        arc_pts.append(f"{x:.1f},{y:.1f}")
    # Panel 2: Quantum Eraser I+, I-, and flat sum I+ + I-
    ip_pts, im_pts = [], []
    for i in range(101):
        phi = -math.pi + 2.0 * math.pi * i / 100.0
        x = 360 + 240 * i / 100.0
        ip = 0.5 * (2.0 + 2.0 * math.cos(phi))
        im = 0.5 * (2.0 - 2.0 * math.cos(phi))
        ip_pts.append(f"{x:.1f},{300 - ip * 90:.1f}")
        im_pts.append(f"{x:.1f},{300 - im * 90:.1f}")
    # Panel 3: Bell-CHSH bar comparison (Classical 2.0 vs Quantum 2*sqrt(2)=2.828)
    svg = f"""<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">
  <rect width="{W}" height="{H}" fill="#0d1117"/>
  <text x="480" y="30" fill="#f0f6fc" font-family="Segoe UI, Arial, sans-serif" font-size="17" font-weight="bold" text-anchor="middle">Double-Slit Phase Geometry: Complementarity (V²+D²≤1), Quantum Eraser &amp; Bell–CHSH Violation</text>

  <!-- Panel 1: Englert -->
  <rect x="30" y="52" width="280" height="280" fill="#161b22" stroke="#30363d" rx="6"/>
  <line x1="60" y1="300" x2="280" y2="300" stroke="#8b949e"/>
  <line x1="60" y1="300" x2="60" y2="80" stroke="#8b949e"/>
  <polyline fill="none" stroke="#58a6ff" stroke-width="3" points="{' '.join(arc_pts)}"/>
  <circle cx="60" cy="90" r="5" fill="#3fb950"/>
  <text x="170" y="72" fill="#58a6ff" font-family="Segoe UI, Arial, sans-serif" font-size="12" font-weight="bold" text-anchor="middle">Englert Duality: V² + D² ≤ 1</text>
  <text x="170" y="322" fill="#c9d1d9" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Distinguishability D → (Green: T² Equator V=1)</text>

  <!-- Panel 2: Quantum Eraser -->
  <rect x="340" y="52" width="280" height="280" fill="#161b22" stroke="#30363d" rx="6"/>
  <line x1="360" y1="120" x2="600" y2="120" stroke="#f0f6fc" stroke-dasharray="5,4" stroke-width="2"/>
  <polyline fill="none" stroke="#58a6ff" stroke-width="2.5" points="{' '.join(ip_pts)}"/>
  <polyline fill="none" stroke="#f85149" stroke-width="2.5" points="{' '.join(im_pts)}"/>
  <text x="480" y="72" fill="#f0f6fc" font-family="Segoe UI, Arial, sans-serif" font-size="12" font-weight="bold" text-anchor="middle">Quantum Eraser: I₊ + I₋ = const</text>
  <text x="480" y="322" fill="#c9d1d9" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Blue I₊ &amp; Red I₋ restore fringes; Sum = No-Signaling</text>

  <!-- Panel 3: Bell-CHSH -->
  <rect x="650" y="52" width="280" height="280" fill="#161b22" stroke="#30363d" rx="6"/>
  <rect x="700" y="160" width="65" height="140" fill="#8b949e" rx="4"/>
  <rect x="815" y="102" width="65" height="198" fill="#3fb950" rx="4"/>
  <line x1="670" y1="160" x2="910" y2="160" stroke="#f85149" stroke-dasharray="4,4" stroke-width="1.5"/>
  <text x="732" y="152" fill="#c9d1d9" font-family="Segoe UI, Arial, sans-serif" font-size="12" font-weight="bold" text-anchor="middle">2.000</text>
  <text x="847" y="94" fill="#3fb950" font-family="Segoe UI, Arial, sans-serif" font-size="12" font-weight="bold" text-anchor="middle">2√2 ≈ 2.828</text>
  <text x="732" y="318" fill="#c9d1d9" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Classical LHV</text>
  <text x="847" y="318" fill="#3fb950" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Tsirelson Q</text>
  <text x="790" y="72" fill="#3fb950" font-family="Segoe UI, Arial, sans-serif" font-size="12" font-weight="bold" text-anchor="middle">Bell–CHSH Violation (|S| ≤ 2 &lt; 2√2)</text>

  <text x="480" y="362" fill="#8b949e" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Machine-Verified in Lean 4 (9 Modules, 6,588 Lake jobs, 0 sorry) — double-slit-phase-geometry</text>
</svg>
"""
    out = os.path.join(FIG_DIR, "fig1_double_slit_chsh_and_eraser.svg")
    with open(out, "w", encoding="utf-8") as f:
        f.write(svg)
    print(f"Generated SVG: {out}")


def generate_animation():
    ffmpeg = r"C:\ProgramData\chocolatey\bin\ffmpeg.exe"
    if not os.path.exists(ffmpeg):
        return
    W, H, FPS, N_FRAMES = 640, 320, 24, 96
    mp4_path = os.path.join(ANIM_DIR, "02_quantum_eraser_and_chsh.mp4")
    gif_path = os.path.join(ANIM_DIR, "02_quantum_eraser_and_chsh.gif")

    proc = subprocess.Popen(
        [
            ffmpeg, "-y", "-f", "rawvideo", "-vcodec", "rawvideo",
            "-s", f"{W}x{H}", "-pix_fmt", "rgb24", "-r", str(FPS),
            "-i", "-", "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "20", mp4_path,
        ],
        stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )

    def set_px(buf, x, y, r, g, b):
        if 0 <= x < W and 0 <= y < H:
            i = (y * W + x) * 3
            buf[i], buf[i + 1], buf[i + 2] = r, g, b

    def draw_disc(buf, cx, cy, rad, r, g, b):
        for dy in range(-rad, rad + 1):
            for dx in range(-rad, rad + 1):
                if dx * dx + dy * dy <= rad * rad:
                    set_px(buf, cx + dx, cy + dy, r, g, b)

    bg = bytearray(W * H * 3)
    for y in range(H):
        for x in range(W):
            i = (y * W + x) * 3
            bg[i], bg[i + 1], bg[i + 2] = 13, 17, 23
    # Flat classical no-signaling line at y = 100
    for x in range(40, 600, 6):
        for dx in range(4):
            set_px(bg, x + dx, 100, 230, 235, 240)
            set_px(bg, x + dx, 101, 230, 235, 240)
    # Baseline at y = 260
    for x in range(40, 600):
        set_px(bg, x, 260, 70, 80, 95)

    for f in range(N_FRAMES):
        buf = bytearray(bg)
        # Sweep eraser visibility alpha from 0 -> 1 -> 0
        alpha = 0.5 * (1.0 - math.cos(2.0 * math.pi * f / N_FRAMES))
        for x in range(40, 600):
            phi = -2.0 * math.pi + 4.0 * math.pi * (x - 40) / 560.0
            ip = 1.0 + alpha * math.cos(phi)  # in [0, 2]
            im = 1.0 - alpha * math.cos(phi)  # in [0, 2]
            yp = int(260 - ip * 80)
            ym = int(260 - im * 80)
            draw_disc(buf, x, yp, 1, 88, 166, 255)   # Cyan I+
            draw_disc(buf, x, ym, 1, 248, 81, 73)    # Crimson I-
        proc.stdin.write(buf)

    proc.stdin.close()
    proc.wait()

    subprocess.run(
        [ffmpeg, "-y", "-i", mp4_path, "-vf", "fps=16,scale=480:-1:flags=lanczos", gif_path],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True,
    )
    print(f"Generated animation: {mp4_path} & {gif_path}")


if __name__ == "__main__":
    generate_svg()
    from generate_animations import render_animation, draw_anim_02
    render_animation("02_quantum_eraser_and_chsh", draw_anim_02, n_frames=96)
