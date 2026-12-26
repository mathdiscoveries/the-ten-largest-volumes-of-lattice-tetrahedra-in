"""Generate body figure: full spectrum gap structure (n=2..5) and 21-polynomial taxonomy."""

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def exhaustive_spectrum(n):
    pts = np.array(
        [(x, y, z) for x in range(n + 1) for y in range(n + 1) for z in range(n + 1)],
        dtype=np.int32,
    )
    m = len(pts)
    seen = np.zeros(2 * n**3 + 1, dtype=bool)
    seen[0] = True
    anchors = [
        i
        for i in range(m)
        if pts[i, 0] <= pts[i, 1] <= pts[i, 2] and 2 * pts[i, 2] <= n
    ]
    px, py, pz = pts[:, 0], pts[:, 1], pts[:, 2]
    for i in anchors:
        dx, dy, dz = px - px[i], py - py[i], pz - pz[i]
        for j in range(m):
            if j == i:
                continue
            a, b, c = int(dx[j]), int(dy[j]), int(dz[j])
            cx = b * dz[j + 1 :] - c * dy[j + 1 :]
            cy = c * dx[j + 1 :] - a * dz[j + 1 :]
            cz = a * dy[j + 1 :] - b * dx[j + 1 :]
            n_k = m - (j + 1)
            for idx_k in range(n_k - 1):
                k = j + 1 + idx_k
                nx_k, ny_k, nz_k = int(cx[idx_k]), int(cy[idx_k]), int(cz[idx_k])
                if nx_k == 0 and ny_k == 0 and nz_k == 0:
                    continue
                vals = np.abs(
                    nx_k * dx[k + 1 :] + ny_k * dy[k + 1 :] + nz_k * dz[k + 1 :]
                )
                seen[vals] = True
    return sorted(int(v) for v in np.flatnonzero(seen))


def pairs_with_max(k):
    return [(u, v) for u in range(k + 1) for v in range(k + 1) if max(u, v) == k]


def x_tuples(a):
    return [
        (p[0], q[0], q[1], p[1])
        for m0 in range(a + 1)
        for p in pairs_with_max(m0)
        for q in pairs_with_max(a - m0)
    ]


def y_tuples(b):
    return [
        (p[0], p[1], q[0], q[1])
        for m0 in range(b + 1)
        for p in pairs_with_max(m0)
        for q in pairs_with_max(b - m0)
    ]


def z_tuples(c):
    return [
        (p[0], q[0], p[1], q[1])
        for m0 in range(c + 1)
        for p in pairs_with_max(m0)
        for q in pairs_with_max(c - m0)
    ]


def poly_coeffs(dx, dy, dz):
    dx0, dx1, dx2, dx3 = dx
    dy0, dy1, dy2, dy3 = dy
    dz0, dz1, dz2, dz3 = dz
    s1 = sum(dx) + sum(dy) + sum(dz)
    q = (
        (dx0 + dx2) * (dy1 + dy3)
        + (dx1 + dx3) * (dy0 + dy2)
        + (dx0 + dx1) * (dz2 + dz3)
        + (dx2 + dx3) * (dz0 + dz1)
        + (dy0 + dy3) * (dz1 + dz2)
        + (dy1 + dy2) * (dz0 + dz3)
    )
    c = (
        -dx0 * dy1 * dz2
        - dx0 * dy1 * dz3
        + dx0 * dy2 * dz1
        - dx0 * dy2 * dz3
        - dx0 * dy3 * dz1
        - dx0 * dy3 * dz2
        - dx1 * dy0 * dz2
        - dx1 * dy0 * dz3
        - dx1 * dy2 * dz0
        - dx1 * dy2 * dz3
        + dx1 * dy3 * dz0
        - dx1 * dy3 * dz2
        - dx2 * dy0 * dz1
        + dx2 * dy0 * dz3
        - dx2 * dy1 * dz0
        - dx2 * dy1 * dz3
        - dx2 * dy3 * dz0
        - dx2 * dy3 * dz1
        - dx3 * dy0 * dz1
        - dx3 * dy0 * dz2
        - dx3 * dy1 * dz0
        + dx3 * dy1 * dz2
        - dx3 * dy2 * dz0
        - dx3 * dy2 * dz1
    )
    return (s1, q, c)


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
        1, 2, figsize=(6.60, 2.16), gridspec_kw={"width_ratios": [1.14, 1.0]}
    )
    fig.patch.set_facecolor("white")

    navy = "#1B365D"
    teal = "#0D7377"
    crimson = "#C0392B"
    light_bg = "#F8FAFC"

    # Left panel: Achievable vs missing integers in [0, 2n^3] normalized by 2n^3 (n=2..5)
    ax1.set_facecolor(light_bg)
    ns_list = [2, 3, 4, 5]
    for row_idx, nv in enumerate(ns_list):
        spec = set(exhaustive_spectrum(nv))
        maxv = 2 * nv**3
        thresh = 2 * nv**3 - 3 * nv**2
        first_gap = next(v for v in range(maxv + 1) if v not in spec)
        y0 = row_idx

        ax1.hlines(y0, 0.0, 1.0, color="#E2E8F0", linewidth=8.0, zorder=1)
        ach_x = [v / maxv for v in spec]
        ax1.vlines(ach_x, y0 - 0.24, y0 + 0.24, color=navy, linewidth=0.75 if nv >= 4 else 1.25, zorder=2)
        ax1.scatter([first_gap / maxv], [y0 + 0.34], marker="v", s=20, color=crimson, zorder=4)
        ax1.vlines([thresh / maxv], y0 - 0.36, y0 + 0.36, color=teal, linewidth=1.35, linestyle="--", zorder=5)

    ax1.plot([], [], color=teal, linestyle="--", linewidth=1.3, label=r"$T(n)$")
    ax1.scatter([], [], marker="v", s=20, color=crimson, label="First gap")
    ax1.plot([], [], color=navy, linewidth=2.0, label="Achievable $6V$")

    ax1.set_yticks([0, 1, 2, 3])
    ax1.set_yticklabels(["$n=2$\n(13/17)", "$n=3$\n(39/55)", "$n=4$\n(90/129)", "$n=5$\n(178/251)"], fontsize=7.2)
    ax1.set_xlim(-0.02, 1.03)
    ax1.set_ylim(-0.55, 4.18)
    ax1.set_xlabel(r"Normalized volume fraction $v / (2n^3)$", fontsize=7.4)
    ax1.set_title("Full volume spectrum and upper-window sparsity", fontsize=8.0, fontweight="bold", color=navy, pad=5)
    ax1.legend(loc="upper center", ncol=3, fontsize=6.4, frameon=True, facecolor="white", framealpha=0.95, edgecolor="#CBD5E1", columnspacing=0.8, handlelength=1.4, borderpad=0.32)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.tick_params(axis="x", labelsize=7.1)

    # Right panel: 21 distinct polynomials from all 436 S<=3 triples plotted in (S1, Q)
    ax2.set_facecolor(light_bg)
    poly_counts = {}
    for abc in [(0, 0, 0), (1, 0, 0), (2, 0, 0), (1, 1, 0), (3, 0, 0), (2, 1, 0), (1, 1, 1)]:
        for dx in x_tuples(abc[0]):
            for dy in y_tuples(abc[1]):
                for dz in z_tuples(abc[2]):
                    key = poly_coeffs(dx, dy, dz)
                    poly_counts[key] = poly_counts.get(key, 0) + 1

    ax2.axvline(3.5, color=teal, linestyle="--", linewidth=1.1, zorder=2)
    ax2.axvspan(-0.55, 3.5, color="#E6EEF8", alpha=0.45, zorder=0)

    by_sq = {}
    for (s1, q, c), cnt in poly_counts.items():
        by_sq.setdefault((s1, q), []).append((c, cnt))

    # Offset coincident (S1, Q) points horizontally by +-0.14 so every marker stays at exact integer Q >= 0
    for (s1, q), items in sorted(by_sq.items()):
        items.sort(key=lambda x: x[0], reverse=True)
        offsets = [0.0] if len(items) == 1 else [-0.14, 0.14]
        for (c, cnt), dx_off in zip(items, offsets):
            is_top = s1 <= 3
            col = navy if is_top else crimson
            marker = "o" if c == 0 else ("^" if c > 0 else "v")
            sz = 26 + 1.15 * cnt
            ax2.scatter([s1 + dx_off], [q], s=sz, marker=marker, color=col, edgecolor="white", linewidth=0.6, alpha=0.92, zorder=4)

    pill = {"boxstyle": "round,pad=0.18", "fc": "white", "ec": "#CBD5E1", "alpha": 0.94}
    ax2.text(1.45, 7.62, "Top-10 ($S_1 \\leq 3$)\n10 cubics, 163 triples", ha="center", va="top", fontsize=6.0, fontweight="bold", color=navy, bbox=pill)
    ax2.text(5.28, 7.62, "Rejected ($S_1 \\geq 4$)\n11 cubics, 273 triples", ha="center", va="top", fontsize=6.0, fontweight="bold", color=crimson, bbox=pill)

    # Put marker-shape legend cleanly in empty upper-left region
    ax2.scatter([], [], s=26, marker="^", color="#475569", label="$C = +1$")
    ax2.scatter([], [], s=26, marker="o", color="#475569", label="$C = 0$")
    ax2.scatter([], [], s=26, marker="v", color="#475569", label=r"$C \in \{-1, -2\}$")
    ax2.legend(loc="center left", bbox_to_anchor=(0.02, 0.54), fontsize=6.4, frameon=True, facecolor="white", framealpha=0.95, edgecolor="#CBD5E1", borderpad=0.35)

    ax2.set_xlim(-0.55, 7.00)
    ax2.set_ylim(-0.55, 8.05)
    ax2.set_xticks([0, 1, 2, 3, 4, 5, 6])
    ax2.set_yticks([0, 1, 2, 3, 4, 5, 6])
    ax2.set_xlabel(r"Total $L_1$ displacement $S_1$", fontsize=7.4)
    ax2.set_ylabel("Linear coefficient $Q$", fontsize=7.4)
    ax2.set_title(r"All 21 cubics from 436 $S \leq 3$ triples", fontsize=8.0, fontweight="bold", color=navy, pad=5)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.tick_params(labelsize=7.1)

    fig.subplots_adjust(left=0.115, right=0.985, bottom=0.18, top=0.88, wspace=0.25)
    out = Path(__file__).resolve().parent / "spectrum_gap_structure.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
