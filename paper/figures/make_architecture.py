"""Generate Section 1 Discovery and Proof Architecture schematic."""

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch


def draw_box(ax, x, y, w, h, title, body, fc, ec, title_color="#1B365D", title_fs=6.4, body_fs=5.65):
    box = FancyBboxPatch(
        (x, y),
        w,
        h,
        boxstyle="round,pad=0.04,rounding_size=0.08",
        facecolor=fc,
        edgecolor=ec,
        linewidth=1.05,
        zorder=3,
    )
    ax.add_patch(box)
    ax.text(
        x + w / 2,
        y + h - 0.13,
        title,
        ha="center",
        va="top",
        fontsize=title_fs,
        fontweight="bold",
        color=title_color,
        zorder=4,
    )
    ax.text(
        x + w / 2,
        y + h - 0.39,
        body,
        ha="center",
        va="top",
        fontsize=body_fs,
        color="#1E293B",
        linespacing=1.32,
        zorder=4,
    )


def draw_arrow(ax, x0, y0, x1, y1, color="#475569"):
    arr = FancyArrowPatch(
        (x0, y0),
        (x1, y1),
        arrowstyle="-|>,head_length=4.4,head_width=2.5",
        color=color,
        linewidth=1.05,
        zorder=2,
    )
    ax.add_patch(arr)


def main() -> None:
    plt.rcParams.update(
        {
            "font.family": "sans-serif",
            "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
        }
    )
    fig, ax = plt.subplots(figsize=(7.00, 2.02))
    fig.patch.set_facecolor("white")
    ax.set_facecolor("white")
    ax.set_xlim(0.0, 15.2)
    ax.set_ylim(0.0, 4.45)
    ax.axis("off")

    navy = "#1B365D"
    teal = "#0D7377"
    crimson = "#B83B2A"
    amber = "#9A5B00"

    # Stage 1
    draw_box(
        ax,
        0.12,
        1.15,
        2.75,
        2.05,
        "1. Level-Chain Identity",
        "Threshold indicator sum:\n"
        r"$\operatorname{signedSixVol}(P) =$" + "\n"
        r"$\Sigma_{t,s,r}\, d(X_t, Y_s, Z_r)$" + "\n"
        "Three decreasing 4-bit\n"
        "chains of vertex masks",
        "#EFF6FF",
        navy,
        navy,
    )

    # Stage 2
    draw_box(
        ax,
        3.22,
        1.15,
        2.78,
        2.05,
        "2. Binary Extremality",
        r"$|d(X,Y,Z)| \leq 2$ on $\{0,1\}^4$;" + "\n"
        r"equality $\Rightarrow |X|=|Y|=|Z|=2$" + "\n"
        "(unique 2-set per chain).\n"
        "Universal upper bound:\n"
        r"$\operatorname{sixVol}(P) \leq n^3 + pqr$",
        "#F0FDFA",
        teal,
        teal,
    )

    # Gate box: Upper-window hypothesis
    draw_box(
        ax,
        6.35,
        1.25,
        2.25,
        1.85,
        "Upper Window",
        r"$n \geq 4$, $v \geq T(n)$" + "\n"
        r"$\Rightarrow v > n^3$" + "\n"
        "Forces regular level\n"
        r"$|d(X^*,Y^*,Z^*)| = 2$" + "\n"
        r"Split at $S = a+b+c$",
        "#FFFBEB",
        amber,
        amber,
    )

    # Stage 3a (top)
    draw_box(
        ax,
        8.95,
        2.32,
        2.95,
        1.70,
        r"3a. $S \geq 4$ (in window)",
        r"$pqr \leq (n-1)^2(n-2)$" + "\n"
        r"$v \leq 2n^3 - 4n^2 + 5n - 2$" + "\n"
        r"$n \geq 5$: impossible ($< T(n)$)" + "\n"
        r"$n = 4$: $v \in \{80, 81, 82\}$",
        "#FEF2F2",
        crimson,
        crimson,
    )

    # Stage 3b (bottom)
    draw_box(
        ax,
        8.95,
        0.16,
        2.95,
        1.88,
        r"3b. $S \leq 3$ (regular level)",
        "Cube symmetry + axis sort\n"
        r"$\Rightarrow$ 436 canonical triples" + "\n"
        r"$\to$ 21 distinct cubics:" + "\n"
        r"$S_1 \leq 3$: 10 cubics ($\geq T(n)$)" + "\n"
        r"$S_1 \geq 4$: 11 cubics ($< T(n)$)",
        "#EFF6FF",
        navy,
        navy,
    )

    # Stage 4
    draw_box(
        ax,
        12.25,
        0.48,
        2.82,
        3.26,
        "4. Pure-Kernel Lean 4",
        "3 main + 3 supporting\n"
        "(6 compared theorems):\n"
        r"$\bullet$ Top-10 for all $n \geq 5$" + "\n"
        r"$\bullet$ Ten explicit witnesses" + "\n"
        r"$\bullet$ Sharpness at $n = 4$" + "\n"
        "  (11 values incl. 82)\n"
        "61 audited declarations,\n"
        "0 sorry, standard axioms",
        "#F8FAFC",
        "#334155",
        navy,
    )

    draw_arrow(ax, 2.93, 2.18, 3.16, 2.18, navy)
    draw_arrow(ax, 6.06, 2.18, 6.29, 2.18, teal)
    draw_arrow(ax, 8.66, 2.50, 8.89, 3.10, crimson)
    draw_arrow(ax, 8.66, 1.86, 8.89, 1.15, navy)
    draw_arrow(ax, 11.96, 3.10, 12.19, 2.55, crimson)
    draw_arrow(ax, 11.96, 1.15, 12.19, 1.65, navy)

    ax.text(
        7.6,
        4.26,
        r"Proof architecture: multilinear level chains, upper-window split ($n \geq 4, v \geq T(n)$), and pure-kernel Lean 4",
        ha="center",
        va="center",
        fontsize=7.8,
        fontweight="bold",
        color=navy,
    )

    fig.subplots_adjust(left=0.01, right=0.99, bottom=0.02, top=0.98)
    out = Path(__file__).resolve().parent / "discovery_architecture.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
