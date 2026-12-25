#!/usr/bin/env python3
"""Generate Figure 1: Record Height Trajectories for cube-root-of-6-map Draft 3.

Panel A: log10(n) vs step for the three record starts 15 (12,356 steps),
         49,775 (50,984 steps), and 2,915,156,363 (198,333 steps).
Panel B: Start 15 detail alongside the 64-bit 70-consecutive-odd-step witness
         13,885,776,609,203,266,287 (33,713 steps, peak 257 bits).
"""

import math
import os
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BASE_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, BASE_DIR)
from compute import orbit_exact

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
TEAL = "#2E86AB"
CORAL = "#A62626"
MUTED = "#4A5568"
RULE = "#C5D4DF"


def downsample_orbit(path, max_pts=900):
    npts = len(path)
    stride = max(1, npts // max_pts)
    idx = list(range(0, npts, stride))
    peak_i = max(range(npts), key=lambda i: path[i])
    if peak_i not in idx:
        idx.append(peak_i)
    if npts - 1 not in idx:
        idx.append(npts - 1)
    idx.sort()
    return [i / 1000.0 for i in idx], [math.log10(path[i]) for i in idx], peak_i


def main():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.0,
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.75,
    })

    p15 = orbit_exact(15)
    p49 = orbit_exact(49775)
    p29 = orbit_exact(2915156363)
    p64 = orbit_exact(13885776609203266287)

    fig = plt.figure(figsize=(7.40, 2.52), dpi=300, facecolor="white")
    gs = fig.add_gridspec(
        1, 2, width_ratios=[1.25, 1.0], wspace=0.25,
        left=0.072, right=0.985, top=0.87, bottom=0.18
    )

    # Panel A: Three record starts
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.set_facecolor("white")
    ax1.grid(axis="y", color="#E6EDF2", linewidth=0.55, zorder=0)

    x29, y29, pk29 = downsample_orbit(p29)
    x49, y49, pk49 = downsample_orbit(p49)
    x15, y15, pk15 = downsample_orbit(p15)

    ax1.plot(x29, y29, color=NAVY, lw=0.85, label="2,915,156,363 (198,333 steps)", zorder=2)
    ax1.plot(x49, y49, color=TEAL, lw=0.95, label="49,775 (50,984 steps)", zorder=3)
    ax1.plot(x15, y15, color=GOLD, lw=1.15, label="15 (12,356 steps)", zorder=4)

    ax1.scatter([pk29 / 1000.0], [math.log10(p29[pk29])], color=NAVY, s=22, zorder=5)
    ax1.annotate("494 bits (149 digits)\nstep 114,199",
                 xy=(pk29 / 1000.0, math.log10(p29[pk29])),
                 xytext=(146, 146), fontsize=6.6, color=DARK_NAVY, fontweight="bold",
                 arrowprops=dict(arrowstyle="-", color=NAVY, lw=0.65))

    ax1.scatter([pk49 / 1000.0], [math.log10(p49[pk49])], color=TEAL, s=20, zorder=5)
    ax1.annotate("241 bits\nstep 14,527",
                 xy=(pk49 / 1000.0, math.log10(p49[pk49])),
                 xytext=(28, 96), fontsize=6.6, color=TEAL, fontweight="bold",
                 arrowprops=dict(arrowstyle="-", color=TEAL, lw=0.65))

    ax1.set_title("A. Record trajectories followed to 1", fontsize=8.2, fontweight="bold",
                  color=DARK_NAVY, pad=6, loc="left")
    ax1.set_xlabel("Step (thousands)", fontsize=7.8, color=DARK_NAVY, labelpad=3)
    ax1.set_ylabel("Height $\\log_{10} n$", fontsize=7.8, color=DARK_NAVY, labelpad=3)
    ax1.set_xlim(0, 206)
    ax1.set_ylim(0, 168)
    ax1.tick_params(labelsize=7.3, colors=MUTED)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper left", frameon=False, fontsize=6.8, handlelength=1.4)

    # Panel B: Start 15 and 64-bit 70-odd-run start
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.set_facecolor("white")
    ax2.grid(axis="y", color="#E6EDF2", linewidth=0.55, zorder=0)

    x64, y64, pk64 = downsample_orbit(p64)
    ax2.plot(x64, y64, color=CORAL, lw=0.90, label="64-bit 70-odd-run (33,713 steps)", zorder=3)
    ax2.plot(x15, y15, color=GOLD, lw=1.15, label="Start 15 (12,356 steps)", zorder=4)

    ax2.scatter([pk15 / 1000.0], [math.log10(p15[pk15])], color=GOLD, edgecolor=DARK_NAVY, lw=0.6, s=24, zorder=5)
    ax2.annotate("41 digits (135 bits)\nstep 10,159",
                 xy=(pk15 / 1000.0, math.log10(p15[pk15])),
                 xytext=(25.5, 2.5), fontsize=6.4, color=DARK_NAVY, fontweight="bold",
                 ha="center", va="bottom",
                 arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.65))

    ax2.scatter([pk64 / 1000.0], [math.log10(p64[pk64])], color=CORAL, s=22, zorder=5)
    ax2.annotate("257 bits\nstep 28,547",
                 xy=(pk64 / 1000.0, math.log10(p64[pk64])),
                 xytext=(29.2, 87.5), fontsize=6.4, color=CORAL, fontweight="bold",
                 ha="center", va="bottom",
                 arrowprops=dict(arrowstyle="-", color=CORAL, lw=0.65))

    ax2.annotate("70 odd steps:\n64 $\\to$ 124 bits",
                 xy=(0.07, math.log10(p64[70])),
                 xytext=(2.5, 73.0), fontsize=6.4, color=CORAL, fontweight="bold",
                 ha="left", va="center",
                 arrowprops=dict(arrowstyle="->", color=CORAL, lw=0.7))

    ax2.set_title("B. Start 15 and 64-bit odd-run witness", fontsize=8.2, fontweight="bold",
                  color=DARK_NAVY, pad=6, loc="left")
    ax2.set_xlabel("Step (thousands)", fontsize=7.8, color=DARK_NAVY, labelpad=3)
    ax2.set_ylabel("Height $\\log_{10} n$", fontsize=7.8, color=DARK_NAVY, labelpad=3)
    ax2.set_xlim(-0.5, 35.5)
    ax2.set_ylim(0, 108)
    ax2.tick_params(labelsize=7.3, colors=MUTED)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="upper left", frameon=False, fontsize=6.6, handlelength=1.4)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "record_trajectories.png")
    fig.savefig(out_path, dpi=300, facecolor="white")
    plt.close(fig)
    print(
        f"Wrote record_trajectories.png (7.40in x 2.52in @ 300 DPI; "
        f"peaks: p15={p15[pk15].bit_length()}b@{pk15}, p49={p49[pk49].bit_length()}b@{pk49}, "
        f"p29={p29[pk29].bit_length()}b@{pk29}, p64={p64[pk64].bit_length()}b@{pk64})"
    )


if __name__ == "__main__":
    main()
