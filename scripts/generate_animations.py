#!/usr/bin/env python3
"""
Pure-Python + ffmpeg HD animation for Paper #3 (double-slit-phase-geometry):
Live sweep of phase coherence γ from 1.0 (pure quantum interference fringes)
to 0.0 (classical particle sum A1^2 + A2^2) and back.
"""
import math
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_DIR = os.path.join(ROOT, "figures", "animations")
os.makedirs(OUT_DIR, exist_ok=True)

W, H = 640, 360
FRAMES = 72


def draw_line(buf, x0, y0, x1, y1, r, g, b):
    dx, dy = abs(x1 - x0), abs(y1 - y0)
    sx = 1 if x0 < x1 else -1
    sy = 1 if y0 < y1 else -1
    err = dx - dy
    while True:
        if 0 <= x0 < W and 0 <= y0 < H:
            idx = (y0 * W + x0) * 3
            buf[idx] = r; buf[idx + 1] = g; buf[idx + 2] = b
        if x0 == x1 and y0 == y1:
            break
        e2 = 2 * err
        if e2 > -dy:
            err -= dy; x0 += sx
        if e2 < dx:
            err += dx; y0 += sy


def render_frame(frame_idx):
    buf = bytearray([15, 23, 42] * (W * H))
    # Baseline axis
    draw_line(buf, 30, H - 35, W - 30, H - 35, 71, 85, 105)
    # Smooth coherence gamma in [0, 1]
    gamma = 0.5 * (1.0 + math.cos(2.0 * math.pi * frame_idx / FRAMES))

    # Top band: simulated detector screen intensity strip (y = 30..85)
    for px in range(30, W - 30):
        x = -4.0 + 8.0 * (px - 30) / (W - 60)
        env = math.exp(-0.22 * x * x)
        intensity = env * (0.5 + 0.5 * gamma * math.cos(6.0 * x))
        c = int(min(255, max(0, intensity * 255)))
        for py in range(30, 82):
            idx = (py * W + px) * 3
            buf[idx] = int(c * 0.15)
            buf[idx + 1] = int(c * 0.85)
            buf[idx + 2] = c

    # Classical envelope (gamma = 0) dashed crimson
    prev = None
    for i in range(320):
        x = -4.0 + 8.0 * i / 319.0
        y = 0.5 * math.exp(-0.22 * x * x)
        px = int(30 + (x + 4.0) / 8.0 * (W - 60))
        py = int((H - 35) - y * 215.0)
        if prev is not None and (i % 3 != 0):
            draw_line(buf, prev[0], prev[1], px, py, 239, 68, 68)
        prev = (px, py)

    # Quantum decohered intensity curve in bright cyan (#22d3ee)
    prev = None
    for i in range(320):
        x = -4.0 + 8.0 * i / 319.0
        env = math.exp(-0.22 * x * x)
        y = env * (0.5 + 0.5 * gamma * math.cos(6.0 * x))
        px = int(30 + (x + 4.0) / 8.0 * (W - 60))
        py = int((H - 35) - y * 215.0)
        if prev is not None:
            draw_line(buf, prev[0], prev[1], px, py, 34, 211, 238)
            draw_line(buf, prev[0], max(0, prev[1] - 1), px, max(0, py - 1), 34, 211, 238)
        prev = (px, py)
    return bytes(buf)


def main():
    mp4_path = os.path.join(OUT_DIR, "01_double_slit_decoherence_sweep.mp4")
    gif_path = os.path.join(OUT_DIR, "01_double_slit_decoherence_sweep.gif")
    proc = subprocess.Popen(
        [
            "ffmpeg", "-y", "-f", "rawvideo", "-vcodec", "rawvideo",
            "-s", f"{W}x{H}", "-pix_fmt", "rgb24", "-r", "24", "-i", "-",
            "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "20", mp4_path,
        ],
        stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    for i in range(FRAMES):
        proc.stdin.write(render_frame(i))
    proc.stdin.close()
    proc.wait()

    subprocess.run(
        ["ffmpeg", "-y", "-i", mp4_path, "-vf", "fps=18,scale=640:-1:flags=lanczos", gif_path],
        check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    print("Generated Double-Slit animation:", mp4_path, gif_path)


if __name__ == "__main__":
    main()
