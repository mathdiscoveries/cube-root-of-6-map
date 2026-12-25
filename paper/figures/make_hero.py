#!/usr/bin/env python3
"""Generate Page-1 wide-banner Hero Graphic for cube-root-of-6-map Draft 3.

Designed at 1:1 print scale (6.50 in x 1.60 in at 300 DPI, 1950 x 480 px,
aspect ratio 4.06:1 inside ouropen's [3.2, 4.2] band) for placement at
width=0.96\\linewidth inside hughes-article.cls.
Zero duplicate claim counts; exact integer arithmetic throughout.
"""

import json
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


def load_census_counts():
    numbers_path = os.path.join(BASE_DIR, "numbers.json")
    with open(numbers_path, encoding="utf-8") as fh:
        vals = json.load(fh)["values"]
    keys = ["census_d_m3", "census_d_m2", "census_d_m1", "census_d_0", "census_d_p1", "census_d_p2", "census_d_p3"]
    return [int(vals[k]["raw"]) for k in keys]


def main():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.0,
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.75,
    })

    fig = plt.figure(figsize=(6.50, 1.60), dpi=300, facecolor="white")
    gs = fig.add_gridspec(
        1, 3, width_ratios=[1.02, 1.05, 1.28], wspace=0.36,
        left=0.072, right=0.988, top=0.82, bottom=0.25
    )

    # Panel A: Hidden 3n block (27 -> 49 -> 89 -> 162 -> 81)
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.set_facecolor("white")
    ax1.grid(axis="y", color="#E6EDF2", linewidth=0.5, zorder=0)

    vals = orbit_exact(27)[:5]
    xs = [0, 1, 2, 3, 4]
    gains = [math.log2(v / 27.0) for v in vals]

    ax1.plot(xs[:4], gains[:4], color=NAVY, lw=1.45, zorder=3)
    ax1.plot(xs[3:], gains[3:], color=CORAL, lw=1.45, ls="--", zorder=3)
    ax1.scatter(xs[:3], gains[:3], color=NAVY, s=19, zorder=4)
    ax1.scatter([3], [gains[3]], color=GOLD, edgecolor=DARK_NAVY, lw=0.75, s=28, zorder=5)
    ax1.scatter([4], [gains[4]], color=CORAL, s=23, zorder=5)

    offsets = [(0.16, 0.28), (0.06, 0.30), (-0.18, 0.28), (-0.22, 0.28), (-0.14, -0.46)]
    labels = ["27", "49", "89", "162=6·27", "81=3·27"]
    for x, y, (dx, dy), lbl in zip(xs, gains, offsets, labels):
        col = DARK_NAVY if x < 4 else CORAL
        ax1.text(x + dx, y + dy, lbl, fontsize=6.4, fontweight="bold",
                 color=col, ha="center", va="center")

    ax1.set_title("Hidden $3n$ block", fontsize=8.0, fontweight="bold",
                  color=DARK_NAVY, pad=5, loc="left")
    ax1.set_xlabel("Step", fontsize=7.5, color=DARK_NAVY, labelpad=2)
    ax1.set_ylabel("$\\log_2(n/27)$", fontsize=7.3, color=DARK_NAVY, labelpad=2)
    ax1.set_xlim(-0.35, 4.45)
    ax1.set_ylim(-0.35, 3.30)
    ax1.set_xticks([0, 1, 2, 3, 4])
    ax1.set_yticks([0, 1, 2, 3])
    ax1.tick_params(labelsize=7.0, colors=MUTED, length=2.2, pad=2)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # Panel B: Offset d = T^3(n) - 6n across 60,569 blocks
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.set_facecolor("white")
    ax2.grid(axis="y", color="#E6EDF2", linewidth=0.5, zorder=0)

    ds = [-3, -2, -1, 0, 1, 2, 3]
    cnts = load_census_counts()
    total = sum(cnts)
    pcts = [100.0 * c / total for c in cnts]
    colors = [TEAL if d != 0 else NAVY for d in ds]

    ax2.bar(ds, pcts, width=0.72, color=colors, zorder=3)
    ax2.text(0, pcts[3] + 2.0, f"{pcts[3]:.1f}%", fontsize=7.0, fontweight="bold",
             color=DARK_NAVY, ha="center", va="bottom")

    ax2.set_title(f"$d = T^3(n) - 6n$ ({total:,} blocks)", fontsize=7.7, fontweight="bold",
                  color=DARK_NAVY, pad=5, loc="left")
    ax2.set_xlabel("Offset $d$", fontsize=7.5, color=DARK_NAVY, labelpad=2)
    ax2.set_ylabel("Share (%)", fontsize=7.3, color=DARK_NAVY, labelpad=2)
    ax2.set_xlim(-3.7, 3.7)
    ax2.set_ylim(0, 44)
    ax2.set_xticks([-3, -2, -1, 0, 1, 2, 3])
    ax2.set_yticks([0, 15, 30])
    ax2.tick_params(labelsize=7.0, colors=MUTED, length=2.2, pad=2)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # Panel C: Record trajectories (log10 height vs step)
    ax3 = fig.add_subplot(gs[0, 2])
    ax3.set_facecolor("white")
    ax3.grid(axis="y", color="#E6EDF2", linewidth=0.5, zorder=0)

    p15 = orbit_exact(15)
    p49 = orbit_exact(49775)
    p29 = orbit_exact(2915156363)

    for path, col, lbl, lw, z in [
        (p29, NAVY, "2.915e9 (198k)", 0.78, 2),
        (p49, TEAL, "49,775 (51k)", 0.88, 3),
        (p15, GOLD, "15 (12.4k)", 1.05, 4),
    ]:
        npts = len(path)
        stride = max(1, npts // 600)
        idx = list(range(0, npts, stride))
        peak_i = max(range(npts), key=lambda i: path[i])
        if peak_i not in idx:
            idx.append(peak_i)
        if npts - 1 not in idx:
            idx.append(npts - 1)
        idx.sort()
        xs_p = [i / 1000.0 for i in idx]
        ys_p = [math.log10(path[i]) for i in idx]
        ax3.plot(xs_p, ys_p, color=col, lw=lw, label=lbl, zorder=z)

    ax3.set_title("Record orbits to 1", fontsize=8.0, fontweight="bold",
                  color=DARK_NAVY, pad=5, loc="left")
    ax3.set_xlabel("Step (thousands)", fontsize=7.5, color=DARK_NAVY, labelpad=2)
    ax3.set_ylabel("$\\log_{10} n$", fontsize=7.3, color=DARK_NAVY, labelpad=2)
    ax3.set_xlim(0, 205)
    ax3.set_ylim(0, 165)
    ax3.set_xticks([0, 50, 100, 150, 200])
    ax3.set_yticks([0, 50, 100, 150])
    ax3.tick_params(labelsize=7.0, colors=MUTED, length=2.2, pad=2)
    ax3.spines["top"].set_visible(False)
    ax3.spines["right"].set_visible(False)
    ax3.legend(loc="upper left", frameon=False, fontsize=6.4, handlelength=1.1,
               borderpad=0.1, labelspacing=0.20)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hero_cube_root_of_6_map.png")
    fig.savefig(out_path, dpi=300, facecolor="white")
    plt.close(fig)
    print(
        f"Wrote hero_cube_root_of_6_map.png (6.50in x 1.60in @ 300 DPI, aspect 4.06:1; "
        f"len(p15)={len(p15)-1}, len(p49)={len(p49)-1}, len(p29)={len(p29)-1}, blocks={total})"
    )


if __name__ == "__main__":
    main()
