# Ten Largest Lattice Tetrahedron Volumes in 3D Cubes (n at Least 5) (Lean 4 Formalization)

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization proving all **6 of 6** compared theorems in `comparator.json` unconditionally (zero `sorry` in `Solution.lean` and the proved library, zero `native_decide`, zero external Lean barriers, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally contains the 6 Palomar Comparator `sorry` placeholders).

- **Result page:** <https://mathdiscoveries.org/results/the-ten-largest-volumes-of-lattice-tetrahedra-in>
- **Credit:** Generated and checked by AI systems.
- **Referee status:** No human mathematician has yet refereed the proof.

## Mathematical Summary

For any four lattice points $P_0, P_1, P_2, P_3 \in \{0, \dots, n\}^3$, let
$$
\operatorname{sixVol}(P_0, P_1, P_2, P_3)
  = \bigl|\det(P_1 - P_0,\; P_2 - P_0,\; P_3 - P_0)\bigr| \in \mathbb{Z}_{\ge 0}
$$
denote $6$ times the Euclidean volume of the simplex $\operatorname{conv}\{P_0, P_1, P_2, P_3\}$.

1. **Classification for all $n \ge 5$ (`ten_largest_volumes_classification`, `C4`):** The integers $v \ge 2n^3 - 3n^2$ arising as $\operatorname{sixVol}(P_0, P_1, P_2, P_3)$ with vertices in $\{0, \dots, n\}^3$ are **exactly the following ten distinct values**, in strictly decreasing order.
   $$
   2n^3,\; n^2(2n - 1),\; n(n^2 + (n - 1)^2),\; 2n^2(n - 1),\; n^3 + (n - 1)^3,
   $$
   $$
   n(2n^2 - 3n + 2),\; (n - 1)(2n^2 - n + 1),\; n(n - 1)(2n - 1),\; (n - 1)^2(2n + 1),\; n^2(2n - 3).
   $$
2. **Sharpness at $n = 4$ (`sharpness_at_four`, `C5`):** For $n = 4$ ($2n^3 - 3n^2 = 80$), the achievable values $v \ge 80$ form an exact **11-element** set consisting of the ten polynomial values $\{128, 112, 100, 96, 91, 88, 87, 84, 81, 80\}$ together with the extra value $82$. The compared theorem `sharpness_at_four` asserts existence of a lattice tetrahedron in $\{0, \dots, 4\}^3$ realizing $82$; the explicit four-vertex witness $(0,0,1), (4,0,4), (4,3,0), (2,4,4)$ is verified in the library proof module `Witnesses.lean` via the unselected helper `isAchievableSixVol_four_82`.

## Compared Theorems (`comparator.json`)

| Claim | Theorem | Scope |
|---|---|---|
| `C0` | `LatticeTetrahedraVolumes.signedSixVol_identities_and_nondegenerate` | $3 \times 3$ and $4 \times 4$ `Matrix.det` identities, $S_4$ vertex-permutation invariance, and injectivity of vertices whenever `sixVol > 0`. |
| `C1` | `LatticeTetrahedraVolumes.topTenList_strictly_decreasing_and_card` | For all $n \ge 4$, `topTenList n` is strictly decreasing, `topTenValues n` has cardinality $10$, and $v \ge 2n^3 - 3n^2$ for all $v \in \mathrm{topTenValues}(n)$. |
| `C2` | `LatticeTetrahedraVolumes.topTenValues_achievable` | For all $n \ge 2$, every value $v \in \mathrm{topTenValues}(n)$ taken by the ten formulas is achievable as $\operatorname{sixVol}$ of a lattice tetrahedron in $\{0, \dots, n\}^3$ (formula values can coincide—at $n = 2$, the fourth and sixth formulas both equal $8$, so $\mathrm{topTenValues}(2)$ has $9$ distinct elements; explicit parametric constructions are supplied as proof witnesses in `Witnesses.lean`). |
| `C3` | `LatticeTetrahedraVolumes.achievable_ge_threshold_mem_topTen` | For all $n \ge 5$, every achievable $v \ge 2n^3 - 3n^2$ lies in $\mathrm{topTenValues}(n)$. |
| `C4` | `LatticeTetrahedraVolumes.ten_largest_volumes_classification` | For $n \ge 5$, the achievable normalized volumes at least $2n^3-3n^2$ form the set `topTenValues n` of cardinality $10$. The list `topTenList n` is strictly decreasing. |
| `C5` | `LatticeTetrahedraVolumes.sharpness_at_four` | Complete 11-element classification of the achievable normalized volumes $v \ge 80$ at $n = 4$ (`insert 82 (topTenValues 4)`), asserting existence of a lattice tetrahedron realizing $82$ (explicit witness tuple verified in `Witnesses.lean` via `isAchievableSixVol_four_82`). |

## Verification Scope

- **Kernel checking:** `lake build` compiles `LatticeTetrahedraVolumes`, `Challenge`, and `Solution` cleanly under Lean `v4.35.0` + Mathlib `v4.35.0`.
- **Replaying verification and sanity checks:** From this Lean directory, run:
  ```bash
  lake build LatticeTetrahedraVolumes.Verify
  lake build LatticeTetrahedraVolumes.Sanity
  ```
- **Axiom checking:** `LatticeTetrahedraVolumes/Verify.lean` runs `#print axioms` on **61 explicitly listed theorems and lemmas** in `LatticeTetrahedraVolumes` (including all 6 compared theorems `C0`–`C5`), confirming only standard axioms `{propext, Classical.choice, Quot.sound}` and zero `sorryAx` / `Lean.ofReduceBool`.
- **Specification sanity checks:** `LatticeTetrahedraVolumes/Sanity.lean` imports `Challenge` and `Mathlib.Tactic.NormNum`. Its six nonvacuity examples comprise four binder-inhabitation checks (C1–C4), a positive-volume example (C0) and an example attaining 82 at n = 4 (C5). Another 19 affirmative and negative tests cover the local definitions in `Challenge.lean`, for 25 tests in total.
- To replay the separate supporting proof for the rejected cubics after `lake build`, run `lake env lean RejectedMaximum.lean`. The theorem `LatticeTetrahedraVolumes.rejected_maximum_for_all_ge_four` is outside the six compared statements.
- **Statement-fidelity audit:** Documented in `LatticeTetrahedraVolumes/fidelity.json`.
- **Note on Palomar Comparator:** Mechanical Palomar Comparator verification runs in the Palomar submission pipeline after submission.

## Prior Work and References

The leading normalized volume $\operatorname{sixVol} = 2n^3$ (Euclidean volume $n^3/3$, attained by the regular inscribed tetrahedron on alternating corners of $[0, n]^3$) is the classical maximum volume of a tetrahedron in the 3D cube $\{0, \dots, n\}^3$—the 3D instance of Hadamard's maximal determinant bound on $\{0, 1\}$- and $\{\pm 1\}$-matrices (surveyed in Browne, Egan, Hegarty, and Ó Catháin 2021, Theorem 1, p. 2 and parallelepiped-volume interpretation, p. 5; see also the broader literature on largest $j$-simplices in $d$-cubes, e.g., M. Hudelson, V. Klee, and D. Larman, *Linear Algebra Appl.* 241–243 (1996), 519–598, whose paywalled full text is unread and noted from bibliographic metadata only). This formalization extends beyond the classical maximum $2n^3$ to classify the entire upper normalized volume spectrum down to the threshold $2n^3 - 3n^2$ for all $n \ge 5$ (and proves exact sharpness at $n = 4$).

A companion preprint and Lean 4 formalization (`LatticeTetrahedraDisplacement`, Tyler B. Hughes, *Displacement law for lattice tetrahedra in the cube: balanced-product maxima*, version 3, December 20, 2026, DOI `10.5281/zenodo.25465048`, <https://mathdiscoveries.org/results/displacement-law-for-lattice-tetrahedra-in-the-c>) proves the exact displacement-indexed maximum $M_n(s)$ across $0 \le s \le 6n - 3$ for all $n \ge 1$. Both findings were recorded on `2026-11-25`, and the displacement companion was archived prior to this revision; our formalization is complementary and self-contained without assuming discovery priority.

Related literature documenting empirical lattice-tetrahedron volume spectra, maximal determinant spectra, low-volume lattice $3$-polytopes, and the companion displacement envelope:

- T. B. Hughes (2026), *Displacement law for lattice tetrahedra in the cube: balanced-product maxima*, Research Preprint (version 3, December 20, 2026), DOI `10.5281/zenodo.25465048`, Lean 4 package `LatticeTetrahedraDisplacement` (<https://mathdiscoveries.org/results/displacement-law-for-lattice-tetrahedra-in-the-c>).

- H. Pfoertner (2005), *Number of different volumes of tetrahedra with vertices in an $(n+1) \times (n+1) \times (n+1)$ grid*, OEIS A103657 (<https://oeis.org/A103657>).
- H. Pfoertner (2005), *Smallest missing integer value of $6V$ for four distinct vertices in an $(n+1) \times (n+1) \times (n+1)$ grid*, OEIS A103661 (<https://oeis.org/A103661>).
- P. Browne, R. Egan, F. Hegarty, and P. Ó Catháin (2021), *A survey of the Hadamard maximal determinant problem*, Electronic Journal of Combinatorics 28(4), #P4.41 (`doi:10.37236/10367`, `arXiv:2104.06756`).
- R. Shah (2022), *Determinants of binary matrices achieve every integral value up to $\Omega(2^n/n)$*, Linear Algebra and its Applications (`doi:10.1016/j.laa.2022.03.024`, `arXiv:2006.04701`).
- A. Dumitrescu and C. D. Tóth (2008), *On the number of tetrahedra with minimum, unit, and distinct volumes in three-space*, Combinatorics, Probability and Computing 17, 203–224 (`doi:10.1017/S096354830700884X`, `arXiv:0710.3810`).
- E. J. Ionascu (2009), *Counting all regular tetrahedra in $\{0, 1, \dots, n\}^3$*, `arXiv:0912.1062` (OEIS A103158).
- M. Blanco and F. Santos (2016), *Lattice $3$-polytopes with few lattice points*, SIAM Journal on Discrete Mathematics (`doi:10.1137/15M1014450`, `arXiv:1409.6701`).
- G. Balletti (2020), *Enumeration of lattice polytopes by their volume*, Discrete & Computational Geometry (`doi:10.1007/s00454-020-00187-y`, `arXiv:1811.03357`).

## Prior Work and Antecedents

- Richard P. Brent, William Orrick, Judy-anne Osborn, Paul Zimmermann, "Maximal determinants and saturated D-optimal designs of orders 19 and 37" ([arXiv:1112.4160](https://arxiv.org/abs/1112.4160)).
- James East, Michael Hendriksen, Laurence Park, "On the enumeration of integer tetrahedra" ([arXiv:2112.00899](https://arxiv.org/abs/2112.00899)).
- Girtrude Hamm, "Classification of width 1 lattice tetrahedra by their multi-width" ([arXiv:2304.03627](https://arxiv.org/abs/2304.03627)).
- Matthew Hudelson, Victor Klee, David Larman, "Largest j-simplices in d-cubes: Some relatives of the hadamard maximum determinant problem" ([doi:10.1016/0024-3795(95)00541-2](https://doi.org/10.1016/0024-3795(95)00541-2)).
- Muhammad Afifurrahman, "A uniform formula on the number of integer matrices with given determinant and height" ([doi:10.1016/j.jnt.2025.10.011](https://doi.org/10.1016/j.jnt.2025.10.011)).
- Stavros A. Chatzopoulos, "D-Optimal Saturated Factorial Designs with Three Factors" ([doi:10.3390/math14213987](https://doi.org/10.3390/math14213987)).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
