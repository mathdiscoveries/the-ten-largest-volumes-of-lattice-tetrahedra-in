/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

module

public import LatticeTetrahedraVolumes.LevelChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supporting Certificate for the Maximum Rejected Low-Deficiency Cubic

Proves in pure-kernel Lean 4 (as an independent supporting module outside the six compared
declarations) that across all `436` canonical low-deficiency triples in `allValidTriples`:
1. For every `n ≥ 4`, every rejected triple (`isTopTenCoeff = false`) satisfies
   `signedSixVol (canonTet n t) ≤ R(n) := 2n³ - 4n² + 3n - 1`.
2. The explicit `(a, b, c) = (1, 1, 1)` displacement witness
   `((0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 1))` lies in `allValidTriples`, is rejected,
   and attains `signedSixVol = R(n)` for every `n`.
3. For every `n ≥ 4`, the threshold gap satisfies `T(n) - R(n) = n² - 3n + 1 ≥ 5`.
-/

@[expose] public section

namespace LatticeTetrahedraVolumes

/-- Maximum rejected low-deficiency cubic `R(n) = 2n³ - 4n² + 3n - 1`. -/
def rejectedMaxPoly (n : ℕ) : ℤ :=
  2 * (n : ℤ) ^ 3 - 4 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1

/-- Explicit `(a, b, c) = (1, 1, 1)` displacement witness attaining `rejectedMaxPoly n`. -/
def rejectedMaxWitness :
    (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) :=
  ((0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 1))

/-- Boolean certificate verifying that every rejected triple (`isTopTenCoeff = false`) has
nonnegative shifted-Taylor coefficients for `R(n) - P(n)` in powers of `n - 4`. -/
def checkRejectedMaxTriple
    (t : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let S1 := polyS1 t.1 t.2.1 t.2.2
  let Q := polyQ t.1 t.2.1 t.2.2
  let C := polyC t.1 t.2.1 t.2.2
  isTopTenCoeff S1 Q C ||
    (decide (0 ≤ S1 - 4) &&
     decide (0 ≤ 8 * (S1 - 4) + 3 - Q) &&
     decide (0 ≤ 16 * (S1 - 4) + 4 * (3 - Q) - 1 - C))

/-- Nested bounded-depth certificate checking `checkRejectedMaxTriple` for fixed `(a, b, c)`. -/
def checkRejectedMaxAxis (a b c : ℕ) : Bool :=
  (xTuples a).all fun dx =>
    (yTuples b).all fun dy =>
      (zTuples c).all fun dz =>
        checkRejectedMaxTriple (dx, dy, dz)

private lemma checkRejectedMaxAxis_000 : checkRejectedMaxAxis 0 0 0 = true := by decide
private lemma checkRejectedMaxAxis_100 : checkRejectedMaxAxis 1 0 0 = true := by decide
private lemma checkRejectedMaxAxis_200 : checkRejectedMaxAxis 2 0 0 = true := by decide
private lemma checkRejectedMaxAxis_110 : checkRejectedMaxAxis 1 1 0 = true := by decide
private lemma checkRejectedMaxAxis_300 : checkRejectedMaxAxis 3 0 0 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkRejectedMaxAxis_210 : checkRejectedMaxAxis 2 1 0 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkRejectedMaxAxis_111 : checkRejectedMaxAxis 1 1 1 = true := by decide

/-- Pure-kernel Boolean certificate over all `436` displacement triples in `allValidTriples`. -/
theorem allValidTriples_checkRejectedMax :
    allValidTriples.all checkRejectedMaxTriple = true := by
  rw [List.all_eq_true]
  intro t ht
  simp only [allValidTriples, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with ⟨abc, habc, dx, hdx, dy, hdy, dz, hdz, rfl⟩
  have haxis : checkRejectedMaxAxis abc.1 abc.2.1 abc.2.2 = true := by
    rcases habc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkRejectedMaxAxis_000
    · exact checkRejectedMaxAxis_100
    · exact checkRejectedMaxAxis_200
    · exact checkRejectedMaxAxis_110
    · exact checkRejectedMaxAxis_300
    · exact checkRejectedMaxAxis_210
    · exact checkRejectedMaxAxis_111
  have hx := List.all_eq_true.mp haxis dx hdx
  have hy := List.all_eq_true.mp hx dy hdy
  exact List.all_eq_true.mp hy dz hdz

/-- The explicit witness `((0,0,0,1), (0,0,1,0), (0,1,0,1))` belongs to `allValidTriples`. -/
theorem rejectedMaxWitness_mem_allValidTriples :
    rejectedMaxWitness ∈ allValidTriples := by
  have hx : (0, 0, 0, 1) ∈ xTuples 1 := mem_xTuples (by decide)
  have hy : (0, 0, 1, 0) ∈ yTuples 1 := mem_yTuples (by decide)
  have hz : (0, 1, 0, 1) ∈ zTuples 1 := mem_zTuples (by decide)
  simp only [rejectedMaxWitness, allValidTriples, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨(1, 1, 1), ?_, (0, 0, 0, 1), hx, (0, 0, 1, 0), hy, (0, 1, 0, 1), hz, rfl⟩
  right; right; right; right; right; right; rfl

/-- The explicit witness has cubic coefficients `(S1, Q, C) = (4, 3, -1)`. -/
theorem rejectedMaxWitness_coeffs :
    polyS1 rejectedMaxWitness.1 rejectedMaxWitness.2.1 rejectedMaxWitness.2.2 = 4 ∧
    polyQ rejectedMaxWitness.1 rejectedMaxWitness.2.1 rejectedMaxWitness.2.2 = 3 ∧
    polyC rejectedMaxWitness.1 rejectedMaxWitness.2.1 rejectedMaxWitness.2.2 = -1 := by
  decide

/-- The explicit witness is rejected (`isTopTenCoeff = false`). -/
theorem rejectedMaxWitness_rejected :
    isTopTenCoeff
      (polyS1 rejectedMaxWitness.1 rejectedMaxWitness.2.1 rejectedMaxWitness.2.2)
      (polyQ rejectedMaxWitness.1 rejectedMaxWitness.2.1 rejectedMaxWitness.2.2)
      (polyC rejectedMaxWitness.1 rejectedMaxWitness.2.1 rejectedMaxWitness.2.2) = false := by
  decide

/-- Exact attainment: for every `n : ℕ`, `signedSixVol` of `canonTet` at `rejectedMaxWitness`
equals `rejectedMaxPoly n = 2n³ - 4n² + 3n - 1`. -/
theorem signedSixVol_rejectedMaxWitness (n : ℕ) :
    signedSixVol
      (canonTet n rejectedMaxWitness.1 rejectedMaxWitness.2.1 rejectedMaxWitness.2.2 0)
      (canonTet n rejectedMaxWitness.1 rejectedMaxWitness.2.1 rejectedMaxWitness.2.2 1)
      (canonTet n rejectedMaxWitness.1 rejectedMaxWitness.2.1 rejectedMaxWitness.2.2 2)
      (canonTet n rejectedMaxWitness.1 rejectedMaxWitness.2.1 rejectedMaxWitness.2.2 3) =
    rejectedMaxPoly n := by
  rw [signedSixVol_canonTet_eq_poly]
  rcases rejectedMaxWitness_coeffs with ⟨hS1, hQ, hC⟩
  rw [hS1, hQ, hC, rejectedMaxPoly]
  ring

/-- Universal maximality: for every `n ≥ 4` and every rejected triple `t ∈ allValidTriples`,
`signedSixVol` of `canonTet n t` is at most `rejectedMaxPoly n`. -/
theorem signedSixVol_le_rejectedMaxPoly_of_rejected {n : ℕ} (hn : 4 ≤ n)
    {t : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)}
    (ht : t ∈ allValidTriples)
    (hrej : isTopTenCoeff (polyS1 t.1 t.2.1 t.2.2)
      (polyQ t.1 t.2.1 t.2.2) (polyC t.1 t.2.1 t.2.2) = false) :
    signedSixVol (canonTet n t.1 t.2.1 t.2.2 0) (canonTet n t.1 t.2.1 t.2.2 1)
      (canonTet n t.1 t.2.1 t.2.2 2) (canonTet n t.1 t.2.1 t.2.2 3) ≤
    rejectedMaxPoly n := by
  have hchk : checkRejectedMaxTriple t = true :=
    List.all_eq_true.mp allValidTriples_checkRejectedMax t ht
  simp only [checkRejectedMaxTriple, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hchk
  rcases hchk with htop | ⟨⟨hc2, hc1⟩, hc0⟩
  · rw [hrej] at htop
    cases htop
  · rw [signedSixVol_canonTet_eq_poly]
    set S1 : ℤ := polyS1 t.1 t.2.1 t.2.2
    set Q : ℤ := polyQ t.1 t.2.1 t.2.2
    set C : ℤ := polyC t.1 t.2.1 t.2.2
    set m : ℤ := (n : ℤ) - 4
    have hm : 0 ≤ m := by omega
    have hdiff :
        rejectedMaxPoly n - (2 * (n : ℤ) ^ 3 - S1 * (n : ℤ) ^ 2 + Q * (n : ℤ) + C) =
          (S1 - 4) * m ^ 2 + (8 * (S1 - 4) + 3 - Q) * m +
          (16 * (S1 - 4) + 4 * (3 - Q) - 1 - C) := by
      dsimp only [rejectedMaxPoly, m]
      ring
    have hnonneg :
        0 ≤ (S1 - 4) * m ^ 2 + (8 * (S1 - 4) + 3 - Q) * m +
            (16 * (S1 - 4) + 4 * (3 - Q) - 1 - C) :=
      add_nonneg (add_nonneg (mul_nonneg hc2 (sq_nonneg m)) (mul_nonneg hc1 hm)) hc0
    linarith

/-- Exact threshold gap `T(n) - R(n) = n² - 3n + 1` and lower bound `≥ 5` for every `n ≥ 4`. -/
theorem volumeThreshold_sub_rejectedMaxPoly {n : ℕ} (hn : 4 ≤ n) :
    volumeThreshold n - rejectedMaxPoly n = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1 ∧
    5 ≤ volumeThreshold n - rejectedMaxPoly n := by
  have heq : volumeThreshold n - rejectedMaxPoly n = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1 := by
    dsimp only [volumeThreshold, rejectedMaxPoly]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  set m : ℤ := (n : ℤ) - 4
  have hm : 0 ≤ m := by omega
  have hid : (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1 = m ^ 2 + 5 * m + 5 := by
    dsimp only [m]
    ring
  rw [hid]
  have hsq : 0 ≤ m ^ 2 := sq_nonneg m
  linarith

/-- Combined supporting certificate for all `n ≥ 4`: universal maximality of `R(n)` on rejected
triples in `allValidTriples`, exact attainment by a rejected member of `allValidTriples`, and
exact threshold separation `T(n) - R(n) = n² - 3n + 1 ≥ 5`. -/
theorem rejected_maximum_for_all_ge_four {n : ℕ} (hn : 4 ≤ n) :
    (∀ t ∈ allValidTriples,
      isTopTenCoeff (polyS1 t.1 t.2.1 t.2.2) (polyQ t.1 t.2.1 t.2.2)
        (polyC t.1 t.2.1 t.2.2) = false →
      signedSixVol (canonTet n t.1 t.2.1 t.2.2 0) (canonTet n t.1 t.2.1 t.2.2 1)
        (canonTet n t.1 t.2.1 t.2.2 2) (canonTet n t.1 t.2.1 t.2.2 3) ≤
      rejectedMaxPoly n) ∧
    (∃ t ∈ allValidTriples,
      isTopTenCoeff (polyS1 t.1 t.2.1 t.2.2) (polyQ t.1 t.2.1 t.2.2)
        (polyC t.1 t.2.1 t.2.2) = false ∧
      signedSixVol (canonTet n t.1 t.2.1 t.2.2 0) (canonTet n t.1 t.2.1 t.2.2 1)
        (canonTet n t.1 t.2.1 t.2.2 2) (canonTet n t.1 t.2.1 t.2.2 3) =
      rejectedMaxPoly n) ∧
    volumeThreshold n - rejectedMaxPoly n = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1 ∧
    5 ≤ volumeThreshold n - rejectedMaxPoly n := by
  refine ⟨fun t ht hrej => signedSixVol_le_rejectedMaxPoly_of_rejected hn ht hrej,
    ⟨rejectedMaxWitness, rejectedMaxWitness_mem_allValidTriples,
      rejectedMaxWitness_rejected, signedSixVol_rejectedMaxWitness n⟩,
    volumeThreshold_sub_rejectedMaxPoly hn⟩

end LatticeTetrahedraVolumes

#print axioms LatticeTetrahedraVolumes.rejected_maximum_for_all_ge_four
