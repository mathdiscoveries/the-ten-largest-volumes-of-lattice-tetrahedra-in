"""Generate wide Page-1 hero graphic: top-10 volume spectrum and sharpness crossover."""

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def top_ten_vals(n):
    return [
        2 * n**3,
        n**2 * (2 * n - 1),
        n * (n**2 + (n - 1) ** 2),
        2 * n**2 * (n - 1),
        n**3 + (n - 1) ** 3,
        n * (2 * n**2 - 3 * n + 2),
        (n - 1) * (2 * n**2 - n + 1),
        n * (n - 1) * (2 * n - 1),
        (n - 1) ** 2 * (2 * n + 1),
        n**2 * (2 * n - 3),
    ]


def main() -> None:
    plt.rcParams.update(
        {
            "font.family": "sans-serif",
            "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
            "font.size": 8.0,
            "axes.edgecolor": "#334155",
            "axes.linewidth": 0.75,
        }
    )

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.51, 1.92), gridspec_kw={"width_ratios": [1.14, 1.0]}
    )
    fig.patch.set_facecolor("white")

    navy = "#1B365D"
    teal = "#0D7377"
    crimson = "#C0392B"
    light_bg = "#F8FAFC"
    pill = {"boxstyle": "round,pad=0.15", "fc": "white", "ec": "none", "alpha": 0.92}

    # Left panel: normalized position (v - T(n)) / (3 n^2) for n=4 and n=5
    ax1.set_facecolor(light_bg)
    ax1.axvspan(0.0, 1.0, color="#E6EEF8", alpha=0.55, zorder=0)
    ax1.axvline(0.0, color=teal, linestyle="--", linewidth=1.0, zorder=2)

    for y_row, nv in [(1.0, 4), (0.0, 5)]:
        thresh = 2 * nv**3 - 3 * nv**2
        span = 3 * nv**2
        vals = top_ten_vals(nv)
        ax1.hlines(y_row, -0.16, 1.02, color="#CBD5E1", linewidth=1.0, zorder=1)
        xs = [(v - thresh) / span for v in vals]
        ax1.scatter(xs, [y_row] * len(xs), s=26, color=navy, edgecolor="white", linewidth=0.5, zorder=4)
        if nv == 4:
            x82 = (82 - thresh) / span
            ax1.scatter([x82], [y_row], s=40, marker="D", color=crimson, edgecolor="white", linewidth=0.5, zorder=5)
            ax1.annotate(
                r"$82$ ($S=4$ outlier)",
                xy=(x82, y_row + 0.05),
                xytext=(0.28, 1.36),
                fontsize=7.0,
                fontweight="bold",
                color=crimson,
                bbox=pill,
                arrowprops={"arrowstyle": "->", "color": crimson, "lw": 0.8, "shrinkA": 2, "shrinkB": 3},
            )
            ax1.text(1.0, 1.28, "128", ha="center", va="bottom", fontsize=6.9, color=navy)
            ax1.text(-0.07, 1.28, "80", ha="right", va="bottom", fontsize=6.9, color=teal, bbox=pill)
        else:
            x173 = (173 - thresh) / span
            ax1.scatter([x173], [y_row], s=40, marker="D", color=crimson, edgecolor="white", linewidth=0.5, zorder=5)
            ax1.annotate(
                r"$173$ ($\max < T(5)$)",
                xy=(x173, y_row + 0.05),
                xytext=(0.24, 0.38),
                fontsize=7.0,
                fontweight="bold",
                color=crimson,
                bbox=pill,
                arrowprops={"arrowstyle": "->", "color": crimson, "lw": 0.8, "shrinkA": 2, "shrinkB": 3},
            )
            ax1.text(1.0, -0.28, "250", ha="center", va="top", fontsize=6.9, color=navy)
            ax1.text(0.06, -0.28, "175", ha="left", va="top", fontsize=6.9, color=teal, bbox=pill)

    ax1.set_yticks([0.0, 1.0])
    ax1.set_yticklabels(["$n = 5$\n(10 values $\\geq T$)", "$n = 4$\n(11 values $\\geq T$)"], fontsize=7.2)
    ax1.set_xlim(-0.20, 1.08)
    ax1.set_ylim(-0.56, 1.66)
    ax1.set_xlabel(r"Normalized $(v - T(n)) / (3n^2)$, $T(n) = 2n^3 - 3n^2$", fontsize=7.2)
    ax1.set_title("Top-window spectrum at threshold", fontsize=8.1, fontweight="bold", color=navy, pad=4)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.tick_params(axis="x", labelsize=7.0)

    # Right panel: (v - T(n)) / n^2 vs n for n in [3.5, 10]
    ax2.set_facecolor(light_bg)
    ns = np.linspace(3.5, 10.0, 300)
    polys = [
        3 * ns**2,
        2 * ns**2,
        ns**2 + ns,
        ns**2,
        3 * ns - 1,
        2 * ns,
        2 * ns - 1,
        ns,
        np.ones_like(ns),
        np.zeros_like(ns),
    ]
    for idx, diff in enumerate(polys):
        color = navy if idx < 4 else "#3B6998"
        lw = 1.15 if idx in (0, 4, 9) else 0.72
        ax2.plot(ns, diff / (ns**2), color=color, linewidth=lw, alpha=0.88, zorder=3)

    s4_curve = (-ns**2 + 5 * ns - 2) / (ns**2)
    ax2.plot(ns, s4_curve, color=crimson, linewidth=1.45, zorder=4)
    ax2.axhline(0.0, color=teal, linestyle="--", linewidth=0.9, zorder=2)

    ax2.scatter([4.0, 5.0], [2.0 / 16.0, -2.0 / 25.0], s=30, marker="D", color=crimson, edgecolor="white", linewidth=0.5, zorder=5)
    ax2.annotate(
        r"$n=4$: $v - T = +2$",
        xy=(4.0, 2.0 / 16.0 - 0.04),
        xytext=(3.54, -0.62),
        fontsize=6.3,
        fontweight="bold",
        color=crimson,
        bbox=pill,
        arrowprops={"arrowstyle": "->", "color": crimson, "lw": 0.75, "shrinkA": 2, "shrinkB": 2},
    )
    ax2.annotate(
        r"$n=5$: $v - T = -2$",
        xy=(5.0, -2.0 / 25.0 - 0.04),
        xytext=(6.18, -0.92),
        fontsize=6.3,
        fontweight="bold",
        color=crimson,
        bbox=pill,
        arrowprops={"arrowstyle": "->", "color": crimson, "lw": 0.75, "shrinkA": 2, "shrinkB": 2},
    )
    ax2.text(9.85, 3.07, r"Rank 1: $2n^3$", ha="right", va="bottom", fontsize=6.8, color=navy)
    ax2.text(9.85, 0.56, r"6 curves ($S_1 = 3$)", ha="right", va="bottom", fontsize=6.7, color="#3B6998", bbox=pill)
    ax2.text(9.85, -1.24, r"$S \geq 4$ bound: $n^3+(n-1)^2(n-2)$", ha="right", va="top", fontsize=6.2, color=crimson)

    ax2.set_xlim(3.45, 10.15)
    ax2.set_ylim(-1.68, 3.48)
    ax2.set_xticks([4, 5, 6, 7, 8, 9, 10])
    ax2.set_yticks([0, 1, 2, 3])
    ax2.set_xlabel(r"Cube side length $n$", fontsize=7.2)
    ax2.set_ylabel(r"$(v - T(n)) / n^2$", fontsize=7.2)
    ax2.set_title("Sharpness crossover ($n = 4$ to $5$)", fontsize=8.1, fontweight="bold", color=navy, pad=4)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.tick_params(labelsize=7.0)

    fig.subplots_adjust(left=0.145, right=0.985, bottom=0.22, top=0.86, wspace=0.28)
    out = Path(__file__).resolve().parent / "hero_top_ten_spectrum.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
