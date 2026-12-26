"""Hermetic exact computation script for lattice tetrahedron volumes in {0,...,n}^3."""

import itertools

from ouropen_emit import Emitter


def signed_six_vol(p0, p1, p2, p3):
    x1, y1, z1 = p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2]
    x2, y2, z2 = p2[0] - p0[0], p2[1] - p0[1], p2[2] - p0[2]
    x3, y3, z3 = p3[0] - p0[0], p3[1] - p0[1], p3[2] - p0[2]
    return (
        x1 * (y2 * z3 - z2 * y3)
        - y1 * (x2 * z3 - z2 * x3)
        + z1 * (x2 * y3 - y2 * x3)
    )


def canon_tet(n, dx, dy, dz):
    return (
        (dx[0], dy[0], dz[0]),
        (n - dx[1], dy[1], n - dz[1]),
        (n - dx[2], n - dy[2], dz[2]),
        (dx[3], n - dy[3], n - dz[3]),
    )


def top_ten_list(n):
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


def pairs_with_max(k):
    return [(u, v) for u in range(k + 1) for v in range(k + 1) if max(u, v) == k]


def x_tuples(a):
    out = []
    for m0 in range(a + 1):
        for p in pairs_with_max(m0):
            for q in pairs_with_max(a - m0):
                out.append((p[0], q[0], q[1], p[1]))
    return out


def y_tuples(b):
    out = []
    for m0 in range(b + 1):
        for p in pairs_with_max(m0):
            for q in pairs_with_max(b - m0):
                out.append((p[0], p[1], q[0], q[1]))
    return out


def z_tuples(c):
    out = []
    for m0 in range(c + 1):
        for p in pairs_with_max(m0):
            for q in pairs_with_max(c - m0):
                out.append((p[0], q[0], p[1], q[1]))
    return out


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


def exhaustive_spectrum(n):
    """Exact set of achievable unsigned 6*vol in {0,...,n}^3 via cube symmetry."""
    coords = range(n + 1)
    pts = [(x, y, z) for x in coords for y in coords for z in coords]
    m = len(pts)
    seen = bytearray(2 * n**3 + 1)
    seen[0] = 1
    anchors = [i for i, (x, y, z) in enumerate(pts) if x <= y <= z and 2 * z <= n]
    for i in anchors:
        x0, y0, z0 = pts[i]
        dpts = [(x - x0, y - y0, z - z0) for x, y, z in pts]
        normals = set()
        for j in range(m):
            a, b, c = dpts[j]
            if a == 0 and b == 0 and c == 0:
                continue
            for k in range(j + 1, m):
                f, g, h = dpts[k]
                nx = b * h - c * g
                ny = c * f - a * h
                nz = a * g - b * f
                if nx or ny or nz:
                    if nx < 0 or (nx == 0 and ny < 0) or (nx == 0 and ny == 0 and nz < 0):
                        normals.add((-nx, -ny, -nz))
                    else:
                        normals.add((nx, ny, nz))
        for nx, ny, nz in normals:
            base = nx * x0 + ny * y0 + nz * z0
            xs = [nx * t - base for t in coords]
            ys = [ny * t for t in coords]
            zs = [nz * t for t in coords]
            xys = [xv + yv for xv in xs for yv in ys]
            for xy in xys:
                for zv in zs:
                    v = xy + zv
                    seen[-v if v < 0 else v] = 1
    return [v for v, flag in enumerate(seen) if flag]


def main() -> None:
    e = Emitter()

    # 1. Exhaustive binary determinant check on ({0,1}^4)^3 (4096 total, 512 anchored)
    bin_counts = {-2: 0, -1: 0, 0: 0, 1: 0, 2: 0}
    anchored_total = 0
    anchored_abs2 = 0
    all_abs2_card2 = True
    for X, Y, Z in itertools.product(range(16), repeat=3):
        pts = [((X >> i) & 1, (Y >> i) & 1, (Z >> i) & 1) for i in range(4)]
        d = signed_six_vol(*pts)
        bin_counts[d] += 1
        if abs(d) == 2:
            if not (X.bit_count() == 2 and Y.bit_count() == 2 and Z.bit_count() == 2):
                all_abs2_card2 = False
        if (X & 1) == 0 and (Y & 1) == 0 and (Z & 1) == 0:
            anchored_total += 1
            if abs(d) == 2:
                anchored_abs2 += 1

    bin_total = sum(bin_counts.values())
    bin_abs2 = bin_counts[-2] + bin_counts[2]
    bin_abs1 = bin_counts[-1] + bin_counts[1]
    e.check("bin_total_4096", bin_total == 4096)
    e.check("bin_anchored_512", anchored_total == 512)
    e.check("bin_abs2_forces_card2", all_abs2_card2 and anchored_abs2 == 6 and bin_abs2 == 48)
    e.emit("bin_triples_total", bin_total, note="Total binary mask triples in ({0,1}^4)^3")
    e.emit("bin_triples_anchored", anchored_total, note="Anchored binary mask triples with vertex 0 at origin")
    e.emit("bin_count_abs2", bin_abs2, note="Binary triples with |d(X,Y,Z)| = 2")
    e.emit("bin_count_abs1", bin_abs1, note="Binary triples with |d(X,Y,Z)| = 1")
    e.emit("bin_count_zero", bin_counts[0], note="Binary triples with d(X,Y,Z) = 0")
    e.emit("bin_anchored_abs2", anchored_abs2, note="Anchored binary triples with |d(X,Y,Z)| = 2")

    # 2. All 436 sorted displacement triples with a >= b >= c and a + b + c <= 3
    top_ten_coeffs = {
        (0, 0, 0),
        (1, 0, 0),
        (2, 1, 0),
        (2, 0, 0),
        (3, 3, -1),
        (3, 2, 0),
        (3, 2, -1),
        (3, 1, 0),
        (3, 0, 1),
        (3, 0, 0),
    }
    abc_list = [(0, 0, 0), (1, 0, 0), (2, 0, 0), (1, 1, 0), (3, 0, 0), (2, 1, 0), (1, 1, 1)]
    abc_counts = {}
    poly_map = {}
    all_taylor_ok = True
    all_poly_match_det = True
    all_rej_le_r_ok = True
    has_r_witness = False
    max_rej_val_at4 = -1
    max_rej_val_at5 = -1

    for abc in abc_list:
        cnt = 0
        for dx in x_tuples(abc[0]):
            for dy in y_tuples(abc[1]):
                for dz in z_tuples(abc[2]):
                    cnt += 1
                    s1, q, c = poly_coeffs(dx, dy, dz)
                    poly_map.setdefault((s1, q, c), []).append((abc, dx, dy, dz))
                    for nv in (4, 5, 6, 7):
                        d_dir = signed_six_vol(*canon_tet(nv, dx, dy, dz))
                        d_pol = 2 * nv**3 - s1 * nv**2 + q * nv + c
                        if d_dir != d_pol:
                            all_poly_match_det = False
                    v4 = 128 - 16 * s1 + 4 * q + c
                    pos_ok = (24 - s1 >= 0) and (96 - 8 * s1 + q >= 0) and (v4 >= 0)
                    if (s1, q, c) in top_ten_coeffs:
                        if not pos_ok:
                            all_taylor_ok = False
                    else:
                        gap4 = 16 * (s1 - 3) - 4 * q - c
                        rej_ok = (s1 - 3 >= 0) and (8 * (s1 - 3) - q >= 0) and (gap4 > 0)
                        if not (pos_ok and rej_ok):
                            all_taylor_ok = False
                        # Exact shifted-Taylor certificate for R(n) - P(n) in powers of (n - 4),
                        # where R(n) = 2n^3 - 4n^2 + 3n - 1 corresponds to (S1, Q, C) = (4, 3, -1).
                        rc2 = s1 - 4
                        rc1 = 8 * (s1 - 4) + 3 - q
                        rc0 = 16 * (s1 - 4) + 4 * (3 - q) - 1 - c
                        if not (rc2 >= 0 and rc1 >= 0 and rc0 >= 0):
                            all_rej_le_r_ok = False
                        if (s1, q, c) == (4, 3, -1):
                            has_r_witness = True
                        v5 = 250 - 25 * s1 + 5 * q + c
                        max_rej_val_at4 = max(max_rej_val_at4, v4)
                        max_rej_val_at5 = max(max_rej_val_at5, v5)
        abc_counts[abc] = cnt

    total_sorted = sum(abc_counts.values())
    triples_in_top = sum(len(v) for k, v in poly_map.items() if k in top_ten_coeffs)
    triples_rej = total_sorted - triples_in_top
    e.check("sorted_436_taylor_and_det", total_sorted == 436 and all_taylor_ok and all_poly_match_det)
    e.check("rejected_dominated_by_R_for_all_n_ge_4", all_rej_le_r_ok and has_r_witness)
    e.check("distinct_polys_21", len(poly_map) == 21 and set(top_ten_coeffs).issubset(poly_map.keys()))

    e.emit("sorted_triples_total", total_sorted, note="Total sorted displacement triples with a+b+c <= 3")
    e.emit("sorted_triples_000", abc_counts[(0, 0, 0)], note="Sorted triples for (a,b,c)=(0,0,0)")
    e.emit("sorted_triples_100", abc_counts[(1, 0, 0)], note="Sorted triples for (a,b,c)=(1,0,0)")
    e.emit("sorted_triples_200", abc_counts[(2, 0, 0)], note="Sorted triples for (a,b,c)=(2,0,0)")
    e.emit("sorted_triples_110", abc_counts[(1, 1, 0)], note="Sorted triples for (a,b,c)=(1,1,0)")
    e.emit("sorted_triples_300", abc_counts[(3, 0, 0)], note="Sorted triples for (a,b,c)=(3,0,0)")
    e.emit("sorted_triples_210", abc_counts[(2, 1, 0)], note="Sorted triples for (a,b,c)=(2,1,0)")
    e.emit("sorted_triples_111", abc_counts[(1, 1, 1)], note="Sorted triples for (a,b,c)=(1,1,1)")
    e.emit("distinct_polys_total", len(poly_map), note="Distinct cubic polynomials across all 436 triples")
    e.emit("distinct_polys_top", len(top_ten_coeffs), note="Polynomials >= 2n^3 - 3n^2 (S1 <= 3)")
    e.emit("distinct_polys_rejected", len(poly_map) - len(top_ten_coeffs), note="Rejected polynomials with S1 in {4,5,6}")
    e.emit("triples_in_top_ten", triples_in_top, note="Sorted triples yielding one of the top-10 polynomials")
    e.emit("triples_rejected", triples_rej, note="Sorted triples with S1 >= 4 strictly below 2n^3 - 3n^2")
    e.emit("max_rej_val_at4", max_rej_val_at4, note="Maximum rejected S <= 3 polynomial value at n = 4")
    e.emit("max_rej_val_at5", max_rej_val_at5, note="Maximum rejected S <= 3 polynomial value at n = 5")

    # 3. Exact 64-triple S3 cycle-type decomposition for (1,1,1) unit displacements (S1 = 3)
    orbit_counts = {}
    for i in range(4):
        for j in range(4):
            for k in range(4):
                dx = tuple(1 if t == i else 0 for t in range(4))
                dy = tuple(1 if t == j else 0 for t in range(4))
                dz = tuple(1 if t == k else 0 for t in range(4))
                _, q, c = poly_coeffs(dx, dy, dz)
                orbit_counts[(q, c)] = orbit_counts.get((q, c), 0) + 1
    e.check(
        "unit111_orbit_decomp",
        sum(orbit_counts.values()) == 64
        and orbit_counts == {(3, -1): 8, (2, 0): 12, (2, -1): 12, (1, 0): 24, (0, 1): 4, (0, 0): 4},
    )
    unit_total = sum(orbit_counts.values())
    unit_distinct = orbit_counts[(3, -1)] + orbit_counts[(2, -1)] + orbit_counts[(0, 1)]
    unit_two_vert = orbit_counts[(2, 0)] + orbit_counts[(1, 0)]
    e.emit("unit111_total", unit_total, note="Total (1,1,1) single-unit displacement triples")
    e.emit("unit111_distinct_vertices", unit_distinct, note="(1,1,1) triples on 3 distinct vertices")
    e.emit("unit111_two_vert", unit_two_vert, note="(1,1,1) triples supported on 2 distinct vertices")
    e.emit("unit111_cycle3_orbit", orbit_counts[(3, -1)], note="3-cycle orbit (Q=3, C=-1)")
    e.emit("unit111_transp_orbit", orbit_counts[(2, -1)], note="Transposition orbit (Q=2, C=-1)")
    e.emit("unit111_id_orbit", orbit_counts[(0, 1)], note="Identity-matching orbit (Q=0, C=+1)")

    # 4. Explicit C2 witness verification + sharpness witness family (2n^3 - 4n^2 + 5n - 2)
    witnesses = [
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 1)),
        ((0, 0, 0, 0), (0, 0, 0, 1), (0, 1, 0, 0)),
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 1)),
        ((0, 0, 1, 0), (0, 0, 0, 1), (0, 1, 0, 0)),
        ((0, 0, 0, 0), (0, 0, 0, 1), (0, 2, 0, 0)),
        ((0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0)),
        ((0, 0, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1)),
        ((0, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 0)),
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 2)),
    ]
    witnesses_ok = True
    max_witness_n = 25
    for nv in range(2, max_witness_n + 1):
        claimed = top_ten_list(nv)
        for idx, (dx, dy, dz) in enumerate(witnesses):
            pts = canon_tet(nv, dx, dy, dz)
            in_cube = all(0 <= coord <= nv for p in pts for coord in p)
            vol = abs(signed_six_vol(*pts))
            if not (in_cube and vol == claimed[idx]):
                witnesses_ok = False
    e.check("explicit_witnesses_n2_to_n25", witnesses_ok)
    e.emit("witness_check_max_n", max_witness_n, note="input_param: Upper n in explicit witness verification loop")

    # Emit exact top-10 tables and thresholds for n = 2..6
    for nv in (2, 3, 4, 5, 6):
        e.emit(f"maxvol_n{nv}", 2 * nv**3, note=f"Maximum normalized volume 2n^3 at n = {nv}")
        if nv >= 3:
            e.emit(f"thresh_n{nv}", 2 * nv**3 - 3 * nv**2, note=f"Threshold 2n^3 - 3n^2 at n = {nv}")
        if nv in (4, 5, 6):
            for k, val in enumerate(top_ten_list(nv), start=1):
                e.emit(f"top_n{nv}_r{k}", val, note=f"Rank {k} top-10 polynomial value at n = {nv}")

    sharp_pts_n4 = ((0, 0, 1), (4, 0, 4), (4, 3, 0), (2, 4, 4))
    sharp_witness_n4 = abs(signed_six_vol(*sharp_pts_n4))
    sharp_set_n4 = set(top_ten_list(4)) | {sharp_witness_n4}
    sharp_side = max(c for p in sharp_pts_n4 for c in p)
    sharp_p = sum(1 for t in range(1, sharp_side + 1) if sum(1 for p in sharp_pts_n4 if p[0] >= t) == 2)
    sharp_q = sum(1 for s in range(1, sharp_side + 1) if sum(1 for p in sharp_pts_n4 if p[1] >= s) == 2)
    sharp_r = sum(1 for r in range(1, sharp_side + 1) if sum(1 for p in sharp_pts_n4 if p[2] >= r) == 2)
    e.check("sharp_n4_bound_equality", sharp_side**3 + sharp_p * sharp_q * sharp_r == sharp_witness_n4)
    e.emit("sharp_extra_val", sharp_witness_n4, note="Extra achievable normalized volume >= 80 at n = 4")
    e.emit("sharp_count_n4", len(sharp_set_n4), note="Count of achievable normalized volumes >= 80 at n = 4")
    e.emit("sharp_ncube_n4", sharp_side**3, note="n^3 term for the n = 4 sharpness witness")
    e.emit("sharp_pqr_n4", sharp_p * sharp_q * sharp_r, note="Cardinality-2 triple product p*q*r for the n = 4 sharpness witness")

    # 5. Full exhaustive spectrum in {0,...,n}^3 for n = 1..6 (OEIS A103657 & A103661)
    oeis_a103657 = {1: 3, 2: 13, 3: 39, 4: 90, 5: 178, 6: 309}
    oeis_a103661 = {2: 11, 3: 34, 4: 77, 5: 154, 6: 257}
    spec_ok = True
    for nv in range(1, 7):
        spec = exhaustive_spectrum(nv)
        spec_set = set(spec)
        distinct_cnt = len(spec)
        if distinct_cnt != oeis_a103657[nv]:
            spec_ok = False
        e.emit(f"spec_distinct_n{nv}", distinct_cnt, note=f"Distinct 6*vol in {{0,...,{nv}}}^3 incl. 0 (OEIS A103657)")
        if nv >= 2:
            first_gap = next(v for v in range(2 * nv**3 + 1) if v not in spec_set)
            if first_gap != oeis_a103661[nv]:
                spec_ok = False
            e.emit(f"spec_first_gap_n{nv}", first_gap, note=f"Smallest missing 6*vol in {{0,...,{nv}}}^3 (OEIS A103661)")
            thresh = 2 * nv**3 - 3 * nv**2
            above = [v for v in spec if v >= thresh]
            e.emit(f"spec_above_thresh_n{nv}", len(above), note=f"Achievable 6*vol >= 2n^3 - 3n^2 at n = {nv}")
            total_gaps = (2 * nv**3 + 1) - distinct_cnt
            top_window_len = 3 * nv**2 + 1
            top_gaps = top_window_len - len(above)
            lower_gaps = thresh - (distinct_cnt - len(above))
            e.emit(f"spec_total_gaps_n{nv}", total_gaps, note=f"Total missing integers in [0, 2n^3] at n = {nv}")
            e.emit(f"spec_top_gaps_n{nv}", top_gaps, note=f"Missing integers in [2n^3 - 3n^2, 2n^3] at n = {nv}")
            if nv >= 5:
                e.emit(f"spec_lower_gaps_n{nv}", lower_gaps, note=f"Missing integers strictly below T({nv}) = 2n^3 - 3n^2")
            if nv == 4:
                expected_n4 = sorted(set(top_ten_list(4)) | {82})
                if above != expected_n4:
                    spec_ok = False
            elif nv >= 5:
                expected = sorted(top_ten_list(nv))
                if above != expected:
                    spec_ok = False
                below = [v for v in spec if v < thresh]
                max_below = max(below)
                if lower_gaps != thresh + 10 - distinct_cnt:
                    spec_ok = False
                e.emit(f"spec_eleventh_actual_n{nv}", max_below, note=f"Exhaustively verified 11th largest 6*vol at n = {nv}")

    e.check("exhaustive_spectrum_n1_to_n6_matches_oeis_and_theorems", spec_ok)
    e.save()


if __name__ == "__main__":
    main()
