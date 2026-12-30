/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LatticeTetrahedraVolumes.Basic
public import LatticeTetrahedraVolumes.Witnesses
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Level-Chain Multilinear Decomposition and Volume Classification

Decomposes every lattice tetrahedron `P : Fin 4 → {0, ..., n}³` into decreasing chains of
4-bit threshold masks `xLevel n P t`, `yLevel n P s`, `zLevel n P r` (`t, s, r : Fin n`):
`signedSixVol P = ∑ t s r, binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)`.

1. Over `{0, 1}⁴`, `|binDet X Y Z| ≤ 2`, with equality forcing `|X| = |Y| = |Z| = 2` and a
   regular-tetrahedron triple (uniquely canonicalized under cube reflections and `S₄` to
   `canonX = {1, 2}`, `canonY = {2, 3}`, `canonZ = {1, 3}`).
2. All 2-element masks in one decreasing chain are equal, though many levels can have that mask.
   Let `p`, `q`, `r` be the numbers of x-, y- and z-levels whose mask has two elements, and let
   `a = n - p`, `b = n - q`, `c = n - r` be the deficiencies. Then `sixVol P ≤ n³ + p · q · r`.
3. For every `n ≥ 4`, the cutoff `2n³ - 3n²` exceeds `n³`. Whenever `sixVol P ≥ 2n³ - 3n²`,
   the `n³`-term level sum cannot have `|binDet| ≤ 1` everywhere, forcing at least one
   regular level triple `(t₀, s₀, r₀)` with `|binDet| = 2`
   (`exists_regular_level_of_gt_cube`).
4. For deficiency `a + b + c ≥ 4`, `p · q · r ≤ (n - 1)²(n - 2)`, which forces
   `sixVol P < 2n³ - 3n²` for all `n ≥ 5` and `sixVol P ≤ 82` for `n = 4`.
5. For deficiency `a + b + c ≤ 3` with `sixVol P ≥ 2n³ - 3n²`, cube reflections and an `S₄`
   vertex relabeling send the forced `|binDet| = 2` triple to the canonical masks
   `(canonX, canonY, canonZ)` (fixing the unique 2-element mask on each axis while
   preserving `sixVol` and the deficiencies `a, b, c`); canonical axis swaps then sort
   `a ≥ b ≥ c`, reducing to 436 explicit triples of displacement quadruples with entries
   in `{0, 1, 2, 3}`, verified by
   pure-kernel `decide` to yield either one of the ten polynomials in `topTenValues n` or a
   value strictly below `2n³ - 3n²` for every `n ≥ 4`.

This proves Claims `C3`, `C4`, and `C5` unconditionally.
-/

@[expose] public section

namespace LatticeTetrahedraVolumes

/-! ### Binary Masks and Binary Determinants -/

/-- A subset of the four vertices `{0, 1, 2, 3}` encoded as a boolean indicator function. -/
abbrev Mask : Type := Fin 4 → Bool

/-- Integer indicator `0` or `1` of a boolean. -/
def ind (b : Bool) : ℤ := if b then 1 else 0

/-- Cardinality of a 4-vertex mask. -/
def maskCard (m : Mask) : ℕ :=
  (if m 0 then 1 else 0) + (if m 1 then 1 else 0) +
  (if m 2 then 1 else 0) + (if m 3 then 1 else 0)

/-- Complement of a 4-vertex mask. -/
def flipMask (m : Mask) : Mask := fun i => !(m i)

/-- Canonical regular-tetrahedron masks `{1, 2}`, `{2, 3}`, `{1, 3}`. -/
def canonX : Mask | 0 => false | 1 => true | 2 => true | 3 => false
def canonY : Mask | 0 => false | 1 => false | 2 => true | 3 => true
def canonZ : Mask | 0 => false | 1 => true | 2 => false | 3 => true

/-- Determinant of a binary vertex triple `(X, Y, Z) ∈ ({0, 1}⁴)³`. -/
def binDet (X Y Z : Mask) : ℤ :=
  signedSixVol
    (ind (X 0), ind (Y 0), ind (Z 0))
    (ind (X 1), ind (Y 1), ind (Z 1))
    (ind (X 2), ind (Y 2), ind (Z 2))
    (ind (X 3), ind (Y 3), ind (Z 3))

lemma ind_not (b : Bool) : ind (!b) = 1 - ind b := by
  cases b <;> rfl

private lemma maskCard_le_four (m : Mask) : maskCard m ≤ 4 := by
  have hb : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := by decide
  have h0 := hb (m 0); have h1 := hb (m 1); have h2 := hb (m 2); have h3 := hb (m 3)
  simp only [maskCard]
  omega

lemma maskCard_flipMask (m : Mask) : maskCard (flipMask m) = 4 - maskCard m := by
  have h : ∀ a b c d : Bool,
      ((if (!a) then 1 else 0) + (if (!b) then 1 else 0) +
       (if (!c) then 1 else 0) + (if (!d) then 1 else 0)) =
      4 - ((if a then 1 else 0) + (if b then 1 else 0) +
           (if c then 1 else 0) + (if d then 1 else 0)) := by
    decide
  exact h (m 0) (m 1) (m 2) (m 3)

lemma binDet_flipX (X Y Z : Mask) : binDet (flipMask X) Y Z = -binDet X Y Z := by
  simp only [binDet, flipMask, ind_not, signedSixVol]
  ring

lemma binDet_flipY (X Y Z : Mask) : binDet X (flipMask Y) Z = -binDet X Y Z := by
  simp only [binDet, flipMask, ind_not, signedSixVol]
  ring

lemma binDet_flipZ (X Y Z : Mask) : binDet X Y (flipMask Z) = -binDet X Y Z := by
  simp only [binDet, flipMask, ind_not, signedSixVol]
  ring

/-- The 9-boolean specialization of `binDet` with vertex `0` anchored at `(0, 0, 0)`. -/
private def bdet9 (x1 x2 x3 y1 y2 y3 z1 z2 z3 : Bool) : ℤ :=
  let ax := ind x1; let ay := ind y1; let az := ind z1
  let bx := ind x2; let by_ := ind y2; let bz := ind z2
  let cx := ind x3; let cy := ind y3; let cz := ind z3
  ax * (by_ * cz - bz * cy) - ay * (bx * cz - bz * cx) + az * (bx * cy - by_ * cx)

private lemma binDet_eq_bdet9 {X Y Z : Mask}
    (hx0 : X 0 = false) (hy0 : Y 0 = false) (hz0 : Z 0 = false) :
    binDet X Y Z = bdet9 (X 1) (X 2) (X 3) (Y 1) (Y 2) (Y 3) (Z 1) (Z 2) (Z 3) := by
  simp only [binDet, bdet9, signedSixVol, hx0, hy0, hz0, ind, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Checks one anchored triple. The lemma `checkBdet9_all` verifies all `512` choices of the nine
bits. -/
private def checkBdet9 (x1 x2 x3 y1 y2 y3 z1 z2 z3 : Bool) : Bool :=
  let d := bdet9 x1 x2 x3 y1 y2 y3 z1 z2 z3
  let cx := (if x1 then 1 else 0) + (if x2 then 1 else 0) + (if x3 then 1 else 0)
  let cy := (if y1 then 1 else 0) + (if y2 then 1 else 0) + (if y3 then 1 else 0)
  let cz := (if z1 then 1 else 0) + (if z2 then 1 else 0) + (if z3 then 1 else 0)
  decide (|d| ≤ 2) &&
  (!(decide (|d| = 2)) ||
    (decide (cx = 2) && decide (cy = 2) && decide (cz = 2) &&
     decide ((x1, x2, x3) ≠ (y1, y2, y3)) &&
     decide ((x1, x2, x3) ≠ (z1, z2, z3)) &&
     decide ((y1, y2, y3) ≠ (z1, z2, z3))))

private lemma checkBdet9_all :
    ∀ x1 x2 x3 y1 y2 y3 z1 z2 z3 : Bool,
      checkBdet9 x1 x2 x3 y1 y2 y3 z1 z2 z3 = true := by
  decide

/-- Universal bound `|binDet X Y Z| ≤ 2` over all binary vertex triples. -/
theorem abs_binDet_le_two (X Y Z : Mask) : |binDet X Y Z| ≤ 2 := by
  let X' : Mask := if X 0 then flipMask X else X
  let Y' : Mask := if Y 0 then flipMask Y else Y
  let Z' : Mask := if Z 0 then flipMask Z else Z
  have hX' : X' 0 = false := by cases h0 : X 0 <;> simp [X', flipMask, h0]
  have hY' : Y' 0 = false := by cases h0 : Y 0 <;> simp [Y', flipMask, h0]
  have hZ' : Z' 0 = false := by cases h0 : Z 0 <;> simp [Z', flipMask, h0]
  have hEq : |binDet X' Y' Z'| = |binDet X Y Z| := by
    dsimp only [X', Y', Z']
    cases X 0 <;> cases Y 0 <;> cases Z 0 <;>
      simp [binDet_flipX, binDet_flipY, binDet_flipZ]
  rw [← hEq, binDet_eq_bdet9 hX' hY' hZ']
  have h := checkBdet9_all (X' 1) (X' 2) (X' 3) (Y' 1) (Y' 2) (Y' 3) (Z' 1) (Z' 2) (Z' 3)
  simp only [checkBdet9, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- Achieving `|binDet X Y Z| = 2` forces all three masks to have cardinality `2`. -/
theorem abs_binDet_eq_two_cards {X Y Z : Mask} (h2 : |binDet X Y Z| = 2) :
    maskCard X = 2 ∧ maskCard Y = 2 ∧ maskCard Z = 2 := by
  let X' : Mask := if X 0 then flipMask X else X
  let Y' : Mask := if Y 0 then flipMask Y else Y
  let Z' : Mask := if Z 0 then flipMask Z else Z
  have hX' : X' 0 = false := by cases h0 : X 0 <;> simp [X', flipMask, h0]
  have hY' : Y' 0 = false := by cases h0 : Y 0 <;> simp [Y', flipMask, h0]
  have hZ' : Z' 0 = false := by cases h0 : Z 0 <;> simp [Z', flipMask, h0]
  have hEq : |binDet X' Y' Z'| = 2 := by
    have : |binDet X' Y' Z'| = |binDet X Y Z| := by
      dsimp only [X', Y', Z']
      cases X 0 <;> cases Y 0 <;> cases Z 0 <;>
        simp [binDet_flipX, binDet_flipY, binDet_flipZ]
    rw [this, h2]
  rw [binDet_eq_bdet9 hX' hY' hZ'] at hEq
  have h := checkBdet9_all (X' 1) (X' 2) (X' 3) (Y' 1) (Y' 2) (Y' 3) (Z' 1) (Z' 2) (Z' 3)
  simp only [checkBdet9, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, hEq, not_true_eq_false, false_or] at h
  rcases h with ⟨_, ⟨⟨⟨⟨⟨hcx, hcy⟩, hcz⟩, _⟩, _⟩, _⟩⟩
  have hcardX' : maskCard X' = 2 := by simp [maskCard, hX', hcx]
  have hcardY' : maskCard Y' = 2 := by simp [maskCard, hY', hcy]
  have hcardZ' : maskCard Z' = 2 := by simp [maskCard, hZ', hcz]
  have hX : maskCard X = 2 := by
    cases h0 : X 0
    · simpa [X', h0] using hcardX'
    · simp only [X', h0, ↓reduceIte, maskCard_flipMask] at hcardX'
      have := maskCard_le_four X
      omega
  have hY : maskCard Y = 2 := by
    cases h0 : Y 0
    · simpa [Y', h0] using hcardY'
    · simp only [Y', h0, ↓reduceIte, maskCard_flipMask] at hcardY'
      have := maskCard_le_four Y
      omega
  have hZ : maskCard Z = 2 := by
    cases h0 : Z 0
    · simpa [Z', h0] using hcardZ'
    · simp only [Z', h0, ↓reduceIte, maskCard_flipMask] at hcardZ'
      have := maskCard_le_four Z
      omega
  exact ⟨hX, hY, hZ⟩

/-- Any anchored regular triple (`X 0 = Y 0 = Z 0 = false`, `|binDet X Y Z| = 2`) is carried to
`(canonX, canonY, canonZ)` by a permutation of `Fin 4` fixing `0`. -/
lemma exists_perm_to_canon {X Y Z : Mask}
    (hx0 : X 0 = false) (hy0 : Y 0 = false) (hz0 : Z 0 = false)
    (h2 : |binDet X Y Z| = 2) :
    ∃ σ : Equiv.Perm (Fin 4),
      (fun i => X (σ i)) = canonX ∧
      (fun i => Y (σ i)) = canonY ∧
      (fun i => Z (σ i)) = canonZ := by
  have h2' := h2
  rw [binDet_eq_bdet9 hx0 hy0 hz0] at h2'
  have h := checkBdet9_all (X 1) (X 2) (X 3) (Y 1) (Y 2) (Y 3) (Z 1) (Z 2) (Z 3)
  simp only [checkBdet9, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, h2', not_true_eq_false, false_or] at h
  rcases h with ⟨_, ⟨⟨⟨⟨⟨hcx, hcy⟩, hcz⟩, hxy⟩, hxz⟩, hyz⟩⟩
  have htriple :
      ∀ a b c : Bool,
        ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) = 2) →
        (a, b, c) = (true, true, false) ∨
        (a, b, c) = (false, true, true) ∨
        (a, b, c) = (true, false, true) := by
    decide
  rcases htriple (X 1) (X 2) (X 3) hcx with hx | hx | hx <;>
    rcases htriple (Y 1) (Y 2) (Y 3) hcy with hy | hy | hy <;>
    rcases htriple (Z 1) (Z 2) (Z 3) hcz with hz | hz | hz
  · exact absurd (hx.trans hy.symm) hxy
  · exact absurd (hx.trans hy.symm) hxy
  · exact absurd (hx.trans hy.symm) hxy
  · exact absurd (hx.trans hz.symm) hxz
  · exact absurd (hy.trans hz.symm) hyz
  · refine ⟨1, ?_, ?_, ?_⟩ <;>
      (funext i; fin_cases i <;>
        simp_all [canonX, canonY, canonZ, Prod.mk.injEq])
  · exact absurd (hx.trans hz.symm) hxz
  · refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩ <;>
      (funext i; fin_cases i <;>
        simp_all [canonX, canonY, canonZ, Prod.mk.injEq, Equiv.swap_apply_def])
  · exact absurd (hy.trans hz.symm) hyz
  · exact absurd (hy.trans hz.symm) hyz
  · exact absurd (hx.trans hz.symm) hxz
  · refine ⟨Equiv.swap 1 3, ?_, ?_, ?_⟩ <;>
      (funext i; fin_cases i <;>
        simp_all [canonX, canonY, canonZ, Prod.mk.injEq, Equiv.swap_apply_def])
  · exact absurd (hx.trans hy.symm) hxy
  · exact absurd (hx.trans hy.symm) hxy
  · exact absurd (hx.trans hy.symm) hxy
  · refine ⟨Equiv.swap 1 2 * Equiv.swap 2 3, ?_, ?_, ?_⟩ <;>
      (funext i; fin_cases i <;>
        simp_all [canonX, canonY, canonZ, Prod.mk.injEq, Equiv.swap_apply_def])
  · exact absurd (hx.trans hz.symm) hxz
  · exact absurd (hy.trans hz.symm) hyz
  · exact absurd (hy.trans hz.symm) hyz
  · refine ⟨Equiv.swap 2 3 * Equiv.swap 1 2, ?_, ?_, ?_⟩ <;>
      (funext i; fin_cases i <;>
        simp_all [canonX, canonY, canonZ, Prod.mk.injEq, Equiv.swap_apply_def])
  · exact absurd (hx.trans hz.symm) hxz
  · refine ⟨Equiv.swap 2 3, ?_, ?_, ?_⟩ <;>
      (funext i; fin_cases i <;>
        simp_all [canonX, canonY, canonZ, Prod.mk.injEq, Equiv.swap_apply_def])
  · exact absurd (hy.trans hz.symm) hyz
  · exact absurd (hx.trans hz.symm) hxz
  · exact absurd (hx.trans hy.symm) hxy
  · exact absurd (hx.trans hy.symm) hxy
  · exact absurd (hx.trans hy.symm) hxy

/-! ### Multilinear Level-Chain Decomposition -/

/-- Threshold masks `X_t = {i : x(P i) ≥ t + 1}`, `Y_s`, `Z_r` for `t, s, r : Fin n`. -/
def xLevel (n : ℕ) (P : Fin 4 → LatticePoint) (t : Fin n) : Mask :=
  fun i => decide ((t.1 + 1 : ℤ) ≤ (P i).1)

def yLevel (n : ℕ) (P : Fin 4 → LatticePoint) (s : Fin n) : Mask :=
  fun i => decide ((s.1 + 1 : ℤ) ≤ (P i).2.1)

def zLevel (n : ℕ) (P : Fin 4 → LatticePoint) (r : Fin n) : Mask :=
  fun i => decide ((r.1 + 1 : ℤ) ≤ (P i).2.2)

/-- Every integer `x ∈ {0, ..., n}` equals the sum of its `n` threshold indicators. -/
lemma coord_eq_sum_ind (n : ℕ) (x : ℤ) (h0 : 0 ≤ x) (hn : x ≤ (n : ℤ)) :
    x = ∑ t : Fin n, ind (decide ((t.1 + 1 : ℤ) ≤ x)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hx : x ≤ (k : ℤ)
    · have htop : decide (((Fin.last k).1 + 1 : ℤ) ≤ x) = false := by
        simp only [Fin.val_last, decide_eq_false_iff_not]
        omega
      rw [htop]
      simp only [ind, Bool.false_eq_true, ↓reduceIte, add_zero, Fin.val_castSucc]
      exact ih hx
    · have hxeq : x = (k : ℤ) + 1 := by omega
      have htop : decide (((Fin.last k).1 + 1 : ℤ) ≤ x) = true := by
        simp only [Fin.val_last, decide_eq_true_eq]
        omega
      have hlow : ∀ t : Fin k, decide (((t.castSucc).1 + 1 : ℤ) ≤ x) = true := by
        intro t
        simp only [Fin.val_castSucc, decide_eq_true_eq]
        omega
      rw [htop]
      simp only [hlow, ind, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      exact hxeq

private lemma trilinear_term {n : ℕ} (a b c : Fin n → ℤ) :
    (∑ t : Fin n, a t) * ((∑ s : Fin n, b s) * (∑ r : Fin n, c r)) =
      ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n, a t * (b s * c r) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- Trilinearity of `signedSixVol` in summed coordinate representations. -/
lemma signedSixVol_sum {n : ℕ} (fx fy fz : Fin 4 → Fin n → ℤ) :
    signedSixVol
      (∑ t, fx 0 t, ∑ s, fy 0 s, ∑ r, fz 0 r)
      (∑ t, fx 1 t, ∑ s, fy 1 s, ∑ r, fz 1 r)
      (∑ t, fx 2 t, ∑ s, fy 2 s, ∑ r, fz 2 r)
      (∑ t, fx 3 t, ∑ s, fy 3 s, ∑ r, fz 3 r) =
    ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
      signedSixVol
        (fx 0 t, fy 0 s, fz 0 r) (fx 1 t, fy 1 s, fz 1 r)
        (fx 2 t, fy 2 s, fz 2 r) (fx 3 t, fy 3 s, fz 3 r) := by
  have hexpand : ∀ (x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℤ),
      x1 * (y2 * z3 - z2 * y3) - y1 * (x2 * z3 - z2 * x3) + z1 * (x2 * y3 - y2 * x3) =
        x1 * (y2 * z3) - x1 * (y3 * z2) - x2 * (y1 * z3) +
        x3 * (y1 * z2) + x2 * (y3 * z1) - x3 * (y2 * z1) := by
    intros; ring
  simp only [signedSixVol, hexpand]
  simp only [← Finset.sum_sub_distrib]
  simp only [trilinear_term]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- Multilinear level-chain identity for any lattice tetrahedron in `{0, ..., n}³`. -/
theorem signedSixVol_eq_levelSum {n : ℕ} (P : Fin 4 → LatticePoint)
    (hP : ∀ i, InCube n (P i)) :
    signedSixVol (P 0) (P 1) (P 2) (P 3) =
      ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
        binDet (xLevel n P t) (yLevel n P s) (zLevel n P r) := by
  have hx : ∀ i : Fin 4, (P i).1 = ∑ t : Fin n, ind (xLevel n P t i) := fun i =>
    coord_eq_sum_ind n (P i).1 (hP i).1 (hP i).2.1
  have hy : ∀ i : Fin 4, (P i).2.1 = ∑ s : Fin n, ind (yLevel n P s i) := fun i =>
    coord_eq_sum_ind n (P i).2.1 (hP i).2.2.1 (hP i).2.2.2.1
  have hz : ∀ i : Fin 4, (P i).2.2 = ∑ r : Fin n, ind (zLevel n P r i) := fun i =>
    coord_eq_sum_ind n (P i).2.2 (hP i).2.2.2.2.1 (hP i).2.2.2.2.2
  have hPeq : ∀ i : Fin 4, P i =
      (∑ t : Fin n, ind (xLevel n P t i),
       ∑ s : Fin n, ind (yLevel n P s i),
       ∑ r : Fin n, ind (zLevel n P r i)) := by
    intro i
    rcases hpi : P i with ⟨xi, yi, zi⟩
    have hx' := hx i; have hy' := hy i; have hz' := hz i
    rw [hpi] at hx' hy' hz'
    exact Prod.ext hx' (Prod.ext hy' hz')
  conv_lhs => rw [hPeq 0, hPeq 1, hPeq 2, hPeq 3]
  exact signedSixVol_sum
    (fun i t => ind (xLevel n P t i))
    (fun i s => ind (yLevel n P s i))
    (fun i r => ind (zLevel n P r i))

/-! ### Decreasing Chains and the `n³ + p · q · r` Bound -/

/-- Number of levels of a chain having cardinality `2`. -/
def twoCount {n : ℕ} (L : Fin n → Mask) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => maskCard (L t) = 2)).card

lemma twoCount_le {n : ℕ} (L : Fin n → Mask) : twoCount L ≤ n := by
  calc twoCount L ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- Two comparable 4-vertex masks of equal cardinality `2` must coincide. -/
lemma mask_eq_of_le_of_card_two {m₁ m₂ : Mask}
    (hle : ∀ i, m₁ i = true → m₂ i = true)
    (h1 : maskCard m₁ = 2) (h2 : maskCard m₂ = 2) :
    m₁ = m₂ := by
  funext i
  have h0 := hle 0; have h1' := hle 1; have h2' := hle 2; have h3 := hle 3
  simp only [maskCard] at h1 h2
  fin_cases i <;>
    cases hm0 : m₁ 0 <;> cases hm1 : m₁ 1 <;> cases hm2 : m₁ 2 <;> cases hm3 : m₁ 3 <;>
    cases hn0 : m₂ 0 <;> cases hn1 : m₂ 1 <;> cases hn2 : m₂ 2 <;> cases hn3 : m₂ 3 <;>
    simp_all

lemma xLevel_anti {n : ℕ} (P : Fin 4 → LatticePoint) {t₁ t₂ : Fin n} (h : t₁ ≤ t₂) :
    ∀ i, xLevel n P t₂ i = true → xLevel n P t₁ i = true := by
  intro i hi
  simp only [xLevel, decide_eq_true_eq] at hi ⊢
  omega

lemma yLevel_anti {n : ℕ} (P : Fin 4 → LatticePoint) {s₁ s₂ : Fin n} (h : s₁ ≤ s₂) :
    ∀ i, yLevel n P s₂ i = true → yLevel n P s₁ i = true := by
  intro i hi
  simp only [yLevel, decide_eq_true_eq] at hi ⊢
  omega

lemma zLevel_anti {n : ℕ} (P : Fin 4 → LatticePoint) {r₁ r₂ : Fin n} (h : r₁ ≤ r₂) :
    ∀ i, zLevel n P r₂ i = true → zLevel n P r₁ i = true := by
  intro i hi
  simp only [zLevel, decide_eq_true_eq] at hi ⊢
  omega

/-- Universal bound `sixVol P ≤ n³ + p · q · r` from the level-chain decomposition. -/
theorem sixVol_le_cube_add_prod {n : ℕ} (P : Fin 4 → LatticePoint)
    (hP : ∀ i, InCube n (P i)) :
    sixVol (P 0) (P 1) (P 2) (P 3) ≤
      (n : ℤ) ^ 3 + (twoCount (xLevel n P) : ℤ) * (twoCount (yLevel n P) : ℤ) *
        (twoCount (zLevel n P) : ℤ) := by
  rw [sixVol, signedSixVol_eq_levelSum P hP]
  have hterm : ∀ t s r : Fin n,
      |binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)| ≤
        1 + (if maskCard (xLevel n P t) = 2 then (1 : ℤ) else 0) *
            (if maskCard (yLevel n P s) = 2 then (1 : ℤ) else 0) *
            (if maskCard (zLevel n P r) = 2 then (1 : ℤ) else 0) := by
    intro t s r
    have hle := abs_binDet_le_two (xLevel n P t) (yLevel n P s) (zLevel n P r)
    by_cases h2 : |binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)| = 2
    · obtain ⟨hx, hy, hz⟩ := abs_binDet_eq_two_cards h2
      simp [h2, hx, hy, hz]
    · have hle1 : |binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)| ≤ 1 := by omega
      have hnonneg :
          0 ≤ (if maskCard (xLevel n P t) = 2 then (1 : ℤ) else 0) *
              (if maskCard (yLevel n P s) = 2 then (1 : ℤ) else 0) *
              (if maskCard (zLevel n P r) = 2 then (1 : ℤ) else 0) := by
        split_ifs <;> norm_num
      linarith
  have habs :
      |∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
          binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)| ≤
        ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
          |binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
    exact Finset.abs_sum_le_sum_abs _ _
  refine le_trans habs ?_
  have hsum :
      ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
        |binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)| ≤
      ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
        (1 + (if maskCard (xLevel n P t) = 2 then (1 : ℤ) else 0) *
             (if maskCard (yLevel n P s) = 2 then (1 : ℤ) else 0) *
             (if maskCard (zLevel n P r) = 2 then (1 : ℤ) else 0)) :=
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ =>
      Finset.sum_le_sum fun r _ => hterm t s r
  refine le_trans hsum ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hones : (n : ℤ) * ((n : ℤ) * (n : ℤ)) = (n : ℤ) ^ 3 := by ring
  have hprod :
      ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
        (if maskCard (xLevel n P t) = 2 then (1 : ℤ) else 0) *
        (if maskCard (yLevel n P s) = 2 then (1 : ℤ) else 0) *
        (if maskCard (zLevel n P r) = 2 then (1 : ℤ) else 0) =
      (twoCount (xLevel n P) : ℤ) * (twoCount (yLevel n P) : ℤ) *
        (twoCount (zLevel n P) : ℤ) := by
    have hcount : ∀ L : Fin n → Mask,
        (∑ t : Fin n, if maskCard (L t) = 2 then (1 : ℤ) else 0) = (twoCount L : ℤ) := by
      intro L
      simp only [twoCount, Finset.sum_boole]
    calc ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
          (if maskCard (xLevel n P t) = 2 then (1 : ℤ) else 0) *
          (if maskCard (yLevel n P s) = 2 then (1 : ℤ) else 0) *
          (if maskCard (zLevel n P r) = 2 then (1 : ℤ) else 0)
        = ∑ t : Fin n, ∑ s : Fin n,
            ((if maskCard (xLevel n P t) = 2 then (1 : ℤ) else 0) *
             (if maskCard (yLevel n P s) = 2 then (1 : ℤ) else 0)) *
            (twoCount (zLevel n P) : ℤ) := by
          simp_rw [← Finset.mul_sum, hcount]
      _ = (∑ t : Fin n, ∑ s : Fin n,
            (if maskCard (xLevel n P t) = 2 then (1 : ℤ) else 0) *
            (if maskCard (yLevel n P s) = 2 then (1 : ℤ) else 0)) *
            (twoCount (zLevel n P) : ℤ) := by
          simp_rw [← Finset.sum_mul]
      _ = (∑ t : Fin n,
            (if maskCard (xLevel n P t) = 2 then (1 : ℤ) else 0) *
            (twoCount (yLevel n P) : ℤ)) *
            (twoCount (zLevel n P) : ℤ) := by
          simp_rw [← Finset.mul_sum, hcount]
      _ = (twoCount (xLevel n P) : ℤ) * (twoCount (yLevel n P) : ℤ) *
            (twoCount (zLevel n P) : ℤ) := by
          rw [← Finset.sum_mul, hcount]
  linarith [hones, hprod]

/-- If `a + b + c ≥ 4` with `a, b, c ≤ n` and `n ≥ 4`, then
`(n - a)(n - b)(n - c) ≤ (n - 1)²(n - 2)`. -/
lemma prod_le_of_sum_ge_four {n a b c : ℕ}
    (hn : 4 ≤ n) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hsum : 4 ≤ a + b + c) :
    ((n - a : ℕ) : ℤ) * ((n - b : ℕ) : ℤ) * ((n - c : ℕ) : ℤ) ≤
      ((n : ℤ) - 1) ^ 2 * ((n : ℤ) - 2) := by
  let a' : ℕ := min a 4
  let b' : ℕ := min b (4 - a')
  let c' : ℕ := 4 - a' - b'
  have ha' : a' ≤ a := Nat.min_le_left _ _
  have hb' : b' ≤ b := Nat.min_le_left _ _
  have hc' : c' ≤ c := by omega
  have hsum' : a' + b' + c' = 4 := by omega
  have hsub :
      ((n - a : ℕ) : ℤ) * ((n - b : ℕ) : ℤ) * ((n - c : ℕ) : ℤ) ≤
        ((n : ℤ) - (a' : ℤ)) * ((n : ℤ) - (b' : ℤ)) * ((n : ℤ) - (c' : ℤ)) := by
    have h1 : ((n - a : ℕ) : ℤ) ≤ (n : ℤ) - (a' : ℤ) := by omega
    have h2 : ((n - b : ℕ) : ℤ) ≤ (n : ℤ) - (b' : ℤ) := by omega
    have h3 : ((n - c : ℕ) : ℤ) ≤ (n : ℤ) - (c' : ℤ) := by omega
    have hn2 : (0 : ℤ) ≤ ((n - b : ℕ) : ℤ) := by positivity
    have hn3 : (0 : ℤ) ≤ ((n - c : ℕ) : ℤ) := by positivity
    have h12 : ((n - a : ℕ) : ℤ) * ((n - b : ℕ) : ℤ) ≤
        ((n : ℤ) - (a' : ℤ)) * ((n : ℤ) - (b' : ℤ)) :=
      mul_le_mul h1 h2 hn2 (by omega)
    exact mul_le_mul h12 h3 hn3 (mul_nonneg (by omega) (by omega))
  refine le_trans hsub ?_
  have hni : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hzero : ∀ u v : ℕ, u + v = 4 →
      (n : ℤ) * ((n : ℤ) - (u : ℤ)) * ((n : ℤ) - (v : ℤ)) ≤
        ((n : ℤ) - 1) ^ 2 * ((n : ℤ) - 2) := by
    intro u v huv
    have huvz : (u : ℤ) + (v : ℤ) = 4 := by exact_mod_cast huv
    have hprod4 : (u : ℤ) * (v : ℤ) ≤ 4 := by nlinarith [sq_nonneg ((u : ℤ) - 2)]
    nlinarith
  by_cases ha0 : a' = 0
  · rw [ha0]; simp only [Nat.cast_zero, sub_zero]
    exact hzero b' c' (by omega)
  · by_cases hb0 : b' = 0
    · rw [hb0]; simp only [Nat.cast_zero, sub_zero]
      have hcomm : ((n : ℤ) - (a' : ℤ)) * (n : ℤ) * ((n : ℤ) - (c' : ℤ)) =
          (n : ℤ) * ((n : ℤ) - (a' : ℤ)) * ((n : ℤ) - (c' : ℤ)) := by ring
      rw [hcomm]
      exact hzero a' c' (by omega)
    · by_cases hc0 : c' = 0
      · rw [hc0]; simp only [Nat.cast_zero, sub_zero]
        have hcomm : ((n : ℤ) - (a' : ℤ)) * ((n : ℤ) - (b' : ℤ)) * (n : ℤ) =
            (n : ℤ) * ((n : ℤ) - (a' : ℤ)) * ((n : ℤ) - (b' : ℤ)) := by ring
        rw [hcomm]
        exact hzero a' b' (by omega)
      · have hcases : (a' = 2 ∧ b' = 1 ∧ c' = 1) ∨
            (a' = 1 ∧ b' = 2 ∧ c' = 1) ∨ (a' = 1 ∧ b' = 1 ∧ c' = 2) := by omega
        rcases hcases with ⟨ha2, hb1, hc1⟩ | ⟨ha1, hb2, hc1⟩ | ⟨ha1, hb1, hc2⟩
        · rw [ha2, hb1, hc1]; push_cast; nlinarith
        · rw [ha1, hb2, hc1]; push_cast; nlinarith
        · rw [ha1, hb1, hc2]; push_cast; nlinarith

/-- Reflecting the x-coordinate reverses the order of the x-levels and complements their masks. -/
lemma xLevel_reflectX {n : ℕ} (P : Fin 4 → LatticePoint) (_hP : ∀ i, InCube n (P i))
    (t : Fin n) :
    xLevel n (fun i => reflectX n (P i)) t =
      flipMask (xLevel n P ⟨n - 1 - t.1, by omega⟩) := by
  funext i
  simp only [xLevel, reflectX, flipMask]
  by_cases h : (t.1 + 1 : ℤ) ≤ (n : ℤ) - (P i).1
  · have h' : ¬ ((n - 1 - t.1 : ℕ) + 1 : ℤ) ≤ (P i).1 := by omega
    simp [h, h']
  · have h' : ((n - 1 - t.1 : ℕ) + 1 : ℤ) ≤ (P i).1 := by omega
    simp [h, h']

lemma yLevel_reflectY {n : ℕ} (P : Fin 4 → LatticePoint) (_hP : ∀ i, InCube n (P i))
    (s : Fin n) :
    yLevel n (fun i => reflectY n (P i)) s =
      flipMask (yLevel n P ⟨n - 1 - s.1, by omega⟩) := by
  funext i
  simp only [yLevel, reflectY, flipMask]
  by_cases h : (s.1 + 1 : ℤ) ≤ (n : ℤ) - (P i).2.1
  · have h' : ¬ ((n - 1 - s.1 : ℕ) + 1 : ℤ) ≤ (P i).2.1 := by omega
    simp [h, h']
  · have h' : ((n - 1 - s.1 : ℕ) + 1 : ℤ) ≤ (P i).2.1 := by omega
    simp [h, h']

lemma zLevel_reflectZ {n : ℕ} (P : Fin 4 → LatticePoint) (_hP : ∀ i, InCube n (P i))
    (r : Fin n) :
    zLevel n (fun i => reflectZ n (P i)) r =
      flipMask (zLevel n P ⟨n - 1 - r.1, by omega⟩) := by
  funext i
  simp only [zLevel, reflectZ, flipMask]
  by_cases h : (r.1 + 1 : ℤ) ≤ (n : ℤ) - (P i).2.2
  · have h' : ¬ ((n - 1 - r.1 : ℕ) + 1 : ℤ) ≤ (P i).2.2 := by omega
    simp [h, h']
  · have h' : ((n - 1 - r.1 : ℕ) + 1 : ℤ) ≤ (P i).2.2 := by omega
    simp [h, h']

private lemma card_filter_rev {n : ℕ} (q : Fin n → Prop) [DecidablePred q] :
    (Finset.univ.filter (fun t : Fin n => q ⟨n - 1 - t.1, by omega⟩)).card =
      (Finset.univ.filter q).card := by
  refine Finset.card_bij (fun t _ => (⟨n - 1 - t.1, by omega⟩ : Fin n)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht
  · intro t₁ _ t₂ _ h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp only at this
    omega
  · intro s hs
    refine ⟨⟨n - 1 - s.1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have hidx : (⟨n - 1 - (n - 1 - s.1), by omega⟩ : Fin n) = s := by
        apply Fin.ext; dsimp only; omega
      simpa [hidx] using hs
    · apply Fin.ext; dsimp only; omega

lemma twoCount_flip_rev {n : ℕ} (L : Fin n → Mask) :
    twoCount (fun t : Fin n => flipMask (L ⟨n - 1 - t.1, by omega⟩)) = twoCount L := by
  unfold twoCount
  have hiff : ∀ m : Mask, maskCard (flipMask m) = 2 ↔ maskCard m = 2 := by
    intro m
    rw [maskCard_flipMask]
    have := maskCard_le_four m
    omega
  simp_rw [hiff]
  exact card_filter_rev (fun t : Fin n => maskCard (L t) = 2)

lemma maskCard_comp_perm (m : Mask) (σ : Equiv.Perm (Fin 4)) :
    maskCard (fun i => m (σ i)) = maskCard m := by
  have hsum : ∀ f : Mask, maskCard f = ∑ i : Fin 4, if f i then 1 else 0 := by
    intro f
    simp only [maskCard, Fin.sum_univ_four]
  rw [hsum, hsum]
  exact Equiv.sum_comp σ (fun i => if m i then 1 else 0)

/-! ### Exact 436-Tuple Finite Check for Deficiency `a + b + c ≤ 3` -/

/-- All nonnegative integer pairs `(u, v)` with `max u v = k`. -/
def pairsWithMax (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (k + 1)).flatMap fun u =>
    (List.range (k + 1)).filterMap fun v =>
      if max u v = k then some (u, v) else none

lemma mem_pairsWithMax {k u v : ℕ} (h : max u v = k) : (u, v) ∈ pairsWithMax k := by
  simp only [pairsWithMax, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  exact ⟨u, by omega, v, by omega, h, rfl, rfl⟩

/-- Valid `x`-displacements `(dx0, dx1, dx2, dx3)` with `max dx0 dx3 + max dx1 dx2 = a`. -/
def xTuples (a : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (a + 1)).flatMap fun m0 =>
    (pairsWithMax m0).flatMap fun p =>
      (pairsWithMax (a - m0)).map fun q => (p.1, q.1, q.2, p.2)

/-- Valid `y`-displacements `(dy0, dy1, dy2, dy3)` with `max dy0 dy1 + max dy2 dy3 = b`. -/
def yTuples (b : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (b + 1)).flatMap fun m0 =>
    (pairsWithMax m0).flatMap fun p =>
      (pairsWithMax (b - m0)).map fun q => (p.1, p.2, q.1, q.2)

/-- Valid `z`-displacements `(dz0, dz1, dz2, dz3)` with `max dz0 dz2 + max dz1 dz3 = c`. -/
def zTuples (c : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (c + 1)).flatMap fun m0 =>
    (pairsWithMax m0).flatMap fun p =>
      (pairsWithMax (c - m0)).map fun q => (p.1, q.1, p.2, q.2)

lemma mem_xTuples {a u0 u1 u2 u3 : ℕ} (h : max u0 u3 + max u1 u2 = a) :
    (u0, u1, u2, u3) ∈ xTuples a := by
  simp only [xTuples, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨max u0 u3, by omega, (u0, u3), mem_pairsWithMax rfl,
    (u1, u2), mem_pairsWithMax (by omega), rfl⟩

lemma mem_yTuples {b u0 u1 u2 u3 : ℕ} (h : max u0 u1 + max u2 u3 = b) :
    (u0, u1, u2, u3) ∈ yTuples b := by
  simp only [yTuples, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨max u0 u1, by omega, (u0, u1), mem_pairsWithMax rfl,
    (u2, u3), mem_pairsWithMax (by omega), rfl⟩

lemma mem_zTuples {c u0 u1 u2 u3 : ℕ} (h : max u0 u2 + max u1 u3 = c) :
    (u0, u1, u2, u3) ∈ zTuples c := by
  simp only [zTuples, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨max u0 u2, by omega, (u0, u2), mem_pairsWithMax rfl,
    (u1, u3), mem_pairsWithMax (by omega), rfl⟩

/-- All `436` displacement triples with `a ≥ b ≥ c` and `a + b + c ≤ 3`. -/
def allValidTriples :
    List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
  [(0, 0, 0), (1, 0, 0), (2, 0, 0), (1, 1, 0), (3, 0, 0), (2, 1, 0), (1, 1, 1)].flatMap
    fun abc =>
      (xTuples abc.1).flatMap fun dx =>
        (yTuples abc.2.1).flatMap fun dy =>
          (zTuples abc.2.2).map fun dz => (dx, dy, dz)

/-- Polynomial coefficients `(S1, Q, C)` in `signedSixVol = 2n³ - S1·n² + Q·n + C`. -/
def polyS1 (dx dy dz : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  (dx.1 : ℤ) + dx.2.1 + dx.2.2.1 + dx.2.2.2 +
  dy.1 + dy.2.1 + dy.2.2.1 + dy.2.2.2 +
  dz.1 + dz.2.1 + dz.2.2.1 + dz.2.2.2

def polyQ (dx dy dz : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  let dx0 : ℤ := dx.1; let dx1 : ℤ := dx.2.1; let dx2 : ℤ := dx.2.2.1; let dx3 : ℤ := dx.2.2.2
  let dy0 : ℤ := dy.1; let dy1 : ℤ := dy.2.1; let dy2 : ℤ := dy.2.2.1; let dy3 : ℤ := dy.2.2.2
  let dz0 : ℤ := dz.1; let dz1 : ℤ := dz.2.1; let dz2 : ℤ := dz.2.2.1; let dz3 : ℤ := dz.2.2.2
  (dx0 + dx2) * (dy1 + dy3) + (dx1 + dx3) * (dy0 + dy2) +
  (dx0 + dx1) * (dz2 + dz3) + (dx2 + dx3) * (dz0 + dz1) +
  (dy0 + dy3) * (dz1 + dz2) + (dy1 + dy2) * (dz0 + dz3)

def polyC (dx dy dz : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  let dx0 : ℤ := dx.1; let dx1 : ℤ := dx.2.1; let dx2 : ℤ := dx.2.2.1; let dx3 : ℤ := dx.2.2.2
  let dy0 : ℤ := dy.1; let dy1 : ℤ := dy.2.1; let dy2 : ℤ := dy.2.2.1; let dy3 : ℤ := dy.2.2.2
  let dz0 : ℤ := dz.1; let dz1 : ℤ := dz.2.1; let dz2 : ℤ := dz.2.2.1; let dz3 : ℤ := dz.2.2.2
  (0 - dx0 * dy1 * dz2 - dx0 * dy1 * dz3 + dx0 * dy2 * dz1 - dx0 * dy2 * dz3 -
    dx0 * dy3 * dz1 - dx0 * dy3 * dz2 - dx1 * dy0 * dz2 - dx1 * dy0 * dz3 -
    dx1 * dy2 * dz0 - dx1 * dy2 * dz3 + dx1 * dy3 * dz0 - dx1 * dy3 * dz2 -
    dx2 * dy0 * dz1 + dx2 * dy0 * dz3 - dx2 * dy1 * dz0 - dx2 * dy1 * dz3 -
    dx2 * dy3 * dz0 - dx2 * dy3 * dz1 - dx3 * dy0 * dz1 - dx3 * dy0 * dz2 -
    dx3 * dy1 * dz0 + dx3 * dy1 * dz2 - dx3 * dy2 * dz0 - dx3 * dy2 * dz1)

/-- Exact polynomial identity for `signedSixVol` of a displaced canonical tetrahedron. -/
lemma signedSixVol_canonTet_eq_poly (n : ℕ) (dx dy dz : ℕ × ℕ × ℕ × ℕ) :
    signedSixVol (canonTet n dx dy dz 0) (canonTet n dx dy dz 1)
      (canonTet n dx dy dz 2) (canonTet n dx dy dz 3) =
    2 * (n : ℤ) ^ 3 - polyS1 dx dy dz * (n : ℤ) ^ 2 +
      polyQ dx dy dz * (n : ℤ) + polyC dx dy dz := by
  simp only [signedSixVol, canonTet, polyS1, polyQ, polyC]
  ring

/-- The ten coefficient triples `(S1, Q, C)` corresponding to `topTenList n`. -/
def isTopTenCoeff (S1 Q C : ℤ) : Bool :=
  decide ((S1, Q, C) = (0, 0, 0)) ||
  decide ((S1, Q, C) = (1, 0, 0)) ||
  decide ((S1, Q, C) = (2, 1, 0)) ||
  decide ((S1, Q, C) = (2, 0, 0)) ||
  decide ((S1, Q, C) = (3, 3, -1)) ||
  decide ((S1, Q, C) = (3, 2, 0)) ||
  decide ((S1, Q, C) = (3, 2, -1)) ||
  decide ((S1, Q, C) = (3, 1, 0)) ||
  decide ((S1, Q, C) = (3, 0, 1)) ||
  decide ((S1, Q, C) = (3, 0, 0))

/-- Decidable certificate verifying that each displacement triple has non-negative determinant
for all `n ≥ 4`, and either matches `topTenValues n` or stays strictly below `2n³ - 3n²`
for all `n ≥ 4`. -/
def checkTriple (t : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let S1 := polyS1 t.1 t.2.1 t.2.2
  let Q := polyQ t.1 t.2.1 t.2.2
  let C := polyC t.1 t.2.1 t.2.2
  decide (0 ≤ 24 - S1) &&
  decide (0 ≤ 96 - 8 * S1 + Q) &&
  decide (0 ≤ 128 - 16 * S1 + 4 * Q + C) &&
  (isTopTenCoeff S1 Q C ||
    (decide (0 ≤ S1 - 3) &&
     decide (0 ≤ 8 * (S1 - 3) - Q) &&
     decide (0 < 16 * (S1 - 3) - 4 * Q - C)))

/-- Nested certificate for a fixed `(a, b, c)`. The seven checks below together cover all `436`
sorted displacement triples of total deficiency at most three. -/
def checkAxisTriple (a b c : ℕ) : Bool :=
  (xTuples a).all fun dx =>
    (yTuples b).all fun dy =>
      (zTuples c).all fun dz =>
        checkTriple (dx, dy, dz)

private lemma checkAxis_000 : checkAxisTriple 0 0 0 = true := by decide
private lemma checkAxis_100 : checkAxisTriple 1 0 0 = true := by decide
private lemma checkAxis_200 : checkAxisTriple 2 0 0 = true := by decide
private lemma checkAxis_110 : checkAxisTriple 1 1 0 = true := by decide
private lemma checkAxis_300 : checkAxisTriple 3 0 0 = true := by decide
private lemma checkAxis_210 : checkAxisTriple 2 1 0 = true := by decide
private lemma checkAxis_111 : checkAxisTriple 1 1 1 = true := by decide

lemma mem_topTenValues_of_isTopTenCoeff (n : ℕ) {S1 Q C : ℤ}
    (h : isTopTenCoeff S1 Q C = true) :
    2 * (n : ℤ) ^ 3 - S1 * (n : ℤ) ^ 2 + Q * (n : ℤ) + C ∈ topTenValues n := by
  rw [topTenValues, List.mem_toFinset]
  simp only [topTenList, List.mem_cons, List.not_mem_nil, or_false]
  simp only [isTopTenCoeff, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq] at h
  rcases h with (((((((((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) |
    ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) |
    ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩)
  · left; ring
  · right; left; ring
  · right; right; left; ring
  · right; right; right; left; ring
  · right; right; right; right; left; ring
  · right; right; right; right; right; left; ring
  · right; right; right; right; right; right; left; ring
  · right; right; right; right; right; right; right; left; ring
  · right; right; right; right; right; right; right; right; left; ring
  · right; right; right; right; right; right; right; right; right; ring

lemma canonTet_mem_topTen_of_deficiency_le_three {n : ℕ} (hn : 4 ≤ n)
    {dx dy dz : ℕ × ℕ × ℕ × ℕ} {a b c : ℕ}
    (ha : max dx.1 dx.2.2.2 + max dx.2.1 dx.2.2.1 = a)
    (hb : max dy.1 dy.2.1 + max dy.2.2.1 dy.2.2.2 = b)
    (hc : max dz.1 dz.2.2.1 + max dz.2.1 dz.2.2.2 = c)
    (hab : b ≤ a) (hbc : c ≤ b) (hsum : a + b + c ≤ 3)
    (hge : volumeThreshold n ≤
      sixVol (canonTet n dx dy dz 0) (canonTet n dx dy dz 1)
        (canonTet n dx dy dz 2) (canonTet n dx dy dz 3)) :
    sixVol (canonTet n dx dy dz 0) (canonTet n dx dy dz 1)
      (canonTet n dx dy dz 2) (canonTet n dx dy dz 3) ∈ topTenValues n := by
  have haxis : checkAxisTriple a b c = true := by
    have hcases : (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨
        (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨
        (a = 3 ∧ b = 0 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨
        (a = 1 ∧ b = 1 ∧ c = 1) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact checkAxis_000
    · exact checkAxis_100
    · exact checkAxis_200
    · exact checkAxis_110
    · exact checkAxis_300
    · exact checkAxis_210
    · exact checkAxis_111
  have hchk : checkTriple (dx, dy, dz) = true := by
    have hx := List.all_eq_true.mp haxis dx (mem_xTuples ha)
    have hy := List.all_eq_true.mp hx dy (mem_yTuples hb)
    exact List.all_eq_true.mp hy dz (mem_zTuples hc)
  simp only [checkTriple, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hpos1, hpos2⟩, hpos3⟩, htop | ⟨⟨hneg1, hneg2⟩, hneg3⟩⟩
  · set S1 := polyS1 dx dy dz
    set Q := polyQ dx dy dz
    set C := polyC dx dy dz
    set m : ℤ := (n : ℤ) - 4
    have hm : 0 ≤ m := by omega
    have hdet := signedSixVol_canonTet_eq_poly n dx dy dz
    have hnonneg : 0 ≤ 2 * (n : ℤ) ^ 3 - S1 * (n : ℤ) ^ 2 + Q * (n : ℤ) + C := by
      have hid : 2 * (n : ℤ) ^ 3 - S1 * (n : ℤ) ^ 2 + Q * (n : ℤ) + C =
          2 * m ^ 3 + (24 - S1) * m ^ 2 + (96 - 8 * S1 + Q) * m +
            (128 - 16 * S1 + 4 * Q + C) := by
        dsimp only [m]; ring
      rw [hid]
      nlinarith [sq_nonneg m]
    rw [sixVol, hdet, abs_of_nonneg hnonneg]
    exact mem_topTenValues_of_isTopTenCoeff n htop
  · exfalso
    set S1 := polyS1 dx dy dz
    set Q := polyQ dx dy dz
    set C := polyC dx dy dz
    set m : ℤ := (n : ℤ) - 4
    have hm : 0 ≤ m := by omega
    have hdet := signedSixVol_canonTet_eq_poly n dx dy dz
    have hnonneg : 0 ≤ 2 * (n : ℤ) ^ 3 - S1 * (n : ℤ) ^ 2 + Q * (n : ℤ) + C := by
      have hid : 2 * (n : ℤ) ^ 3 - S1 * (n : ℤ) ^ 2 + Q * (n : ℤ) + C =
          2 * m ^ 3 + (24 - S1) * m ^ 2 + (96 - 8 * S1 + Q) * m +
            (128 - 16 * S1 + 4 * Q + C) := by
        dsimp only [m]; ring
      rw [hid]
      nlinarith [sq_nonneg m]
    rw [sixVol, hdet, abs_of_nonneg hnonneg, volumeThreshold] at hge
    have hdiff :
        (2 * (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2) -
          (2 * (n : ℤ) ^ 3 - S1 * (n : ℤ) ^ 2 + Q * (n : ℤ) + C) =
        (S1 - 3) * m ^ 2 + (8 * (S1 - 3) - Q) * m + (16 * (S1 - 3) - 4 * Q - C) := by
      dsimp only [m]; ring
    have hlt : 0 < (S1 - 3) * m ^ 2 + (8 * (S1 - 3) - Q) * m +
        (16 * (S1 - 3) - 4 * Q - C) := by
      nlinarith [sq_nonneg m]
    linarith

/-! ### Extraction of Canonical Displacements and Main Classification -/

private lemma card_fin_interval {n l u : ℕ} (_hlu : l ≤ u) (hun : u ≤ n) :
    (Finset.univ.filter (fun t : Fin n => l ≤ t.1 ∧ t.1 < u)).card = u - l := by
  have hbij :
      (Finset.univ.filter (fun t : Fin n => l ≤ t.1 ∧ t.1 < u)).card =
        (Finset.Ico l u).card := by
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at ht ⊢
      exact ht
    · intro t₁ _ t₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
  rw [hbij, Nat.card_Ico]

private lemma xLevel_canonTet_iff {n : ℕ} {dx dy dz : ℕ × ℕ × ℕ × ℕ}
    (hx1 : dx.2.1 ≤ n) (hx2 : dx.2.2.1 ≤ n) (t : Fin n) :
    xLevel n (canonTet n dx dy dz) t = canonX ↔
      max dx.1 dx.2.2.2 ≤ t.1 ∧ t.1 < n - max dx.2.1 dx.2.2.1 := by
  constructor
  · intro ht
    have h0 : ¬ ((t.1 + 1 : ℤ) ≤ (dx.1 : ℤ)) := of_decide_eq_false (congrFun ht 0)
    have h1 : (t.1 + 1 : ℤ) ≤ (n : ℤ) - (dx.2.1 : ℤ) := of_decide_eq_true (congrFun ht 1)
    have h2 : (t.1 + 1 : ℤ) ≤ (n : ℤ) - (dx.2.2.1 : ℤ) := of_decide_eq_true (congrFun ht 2)
    have h3 : ¬ ((t.1 + 1 : ℤ) ≤ (dx.2.2.2 : ℤ)) := of_decide_eq_false (congrFun ht 3)
    omega
  · intro ⟨hlo, hhi⟩
    funext i
    match i with
    | 0 => exact decide_eq_false (by dsimp [canonTet]; omega)
    | 1 => exact decide_eq_true (by dsimp [canonTet]; omega)
    | 2 => exact decide_eq_true (by dsimp [canonTet]; omega)
    | 3 => exact decide_eq_false (by dsimp [canonTet]; omega)

private lemma yLevel_canonTet_iff {n : ℕ} {dx dy dz : ℕ × ℕ × ℕ × ℕ}
    (hy2 : dy.2.2.1 ≤ n) (hy3 : dy.2.2.2 ≤ n) (s : Fin n) :
    yLevel n (canonTet n dx dy dz) s = canonY ↔
      max dy.1 dy.2.1 ≤ s.1 ∧ s.1 < n - max dy.2.2.1 dy.2.2.2 := by
  constructor
  · intro hs
    have h0 : ¬ ((s.1 + 1 : ℤ) ≤ (dy.1 : ℤ)) := of_decide_eq_false (congrFun hs 0)
    have h1 : ¬ ((s.1 + 1 : ℤ) ≤ (dy.2.1 : ℤ)) := of_decide_eq_false (congrFun hs 1)
    have h2 : (s.1 + 1 : ℤ) ≤ (n : ℤ) - (dy.2.2.1 : ℤ) := of_decide_eq_true (congrFun hs 2)
    have h3 : (s.1 + 1 : ℤ) ≤ (n : ℤ) - (dy.2.2.2 : ℤ) := of_decide_eq_true (congrFun hs 3)
    omega
  · intro ⟨hlo, hhi⟩
    funext i
    match i with
    | 0 => exact decide_eq_false (by dsimp [canonTet]; omega)
    | 1 => exact decide_eq_false (by dsimp [canonTet]; omega)
    | 2 => exact decide_eq_true (by dsimp [canonTet]; omega)
    | 3 => exact decide_eq_true (by dsimp [canonTet]; omega)

private lemma zLevel_canonTet_iff {n : ℕ} {dx dy dz : ℕ × ℕ × ℕ × ℕ}
    (hz1 : dz.2.1 ≤ n) (hz3 : dz.2.2.2 ≤ n) (r : Fin n) :
    zLevel n (canonTet n dx dy dz) r = canonZ ↔
      max dz.1 dz.2.2.1 ≤ r.1 ∧ r.1 < n - max dz.2.1 dz.2.2.2 := by
  constructor
  · intro hr
    have h0 : ¬ ((r.1 + 1 : ℤ) ≤ (dz.1 : ℤ)) := of_decide_eq_false (congrFun hr 0)
    have h1 : (r.1 + 1 : ℤ) ≤ (n : ℤ) - (dz.2.1 : ℤ) := of_decide_eq_true (congrFun hr 1)
    have h2 : ¬ ((r.1 + 1 : ℤ) ≤ (dz.2.2.1 : ℤ)) := of_decide_eq_false (congrFun hr 2)
    have h3 : (r.1 + 1 : ℤ) ≤ (n : ℤ) - (dz.2.2.2 : ℤ) := of_decide_eq_true (congrFun hr 3)
    omega
  · intro ⟨hlo, hhi⟩
    funext i
    match i with
    | 0 => exact decide_eq_false (by dsimp [canonTet]; omega)
    | 1 => exact decide_eq_true (by dsimp [canonTet]; omega)
    | 2 => exact decide_eq_false (by dsimp [canonTet]; omega)
    | 3 => exact decide_eq_true (by dsimp [canonTet]; omega)

private lemma twoCount_eq_card_interval {n l u : ℕ} (L : Fin n → Mask) (m : Mask)
    (hcard : ∀ t : Fin n, maskCard (L t) = 2 ↔ L t = m)
    (hiff : ∀ t : Fin n, L t = m ↔ l ≤ t.1 ∧ t.1 < u)
    (hlu : l ≤ u) (hun : u ≤ n) :
    twoCount L = u - l := by
  unfold twoCount
  have hfilt :
      Finset.univ.filter (fun t : Fin n => maskCard (L t) = 2) =
        Finset.univ.filter (fun t : Fin n => l ≤ t.1 ∧ t.1 < u) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hcard t).trans (hiff t)
  rw [hfilt]
  exact card_fin_interval hlu hun

private lemma exists_canonTet_of_inCube {n : ℕ} (P : Fin 4 → LatticePoint)
    (hP : ∀ i, InCube n (P i)) :
    ∃ dx dy dz : ℕ × ℕ × ℕ × ℕ,
      dx.2.1 ≤ n ∧ dx.2.2.1 ≤ n ∧ dy.2.2.1 ≤ n ∧ dy.2.2.2 ≤ n ∧
      dz.2.1 ≤ n ∧ dz.2.2.2 ≤ n ∧ P = canonTet n dx dy dz := by
  rcases hP 0 with ⟨h0x0, _, h0y0, _, h0z0, _⟩
  rcases hP 1 with ⟨h1x0, h1x1, h1y0, _, h1z0, h1z1⟩
  rcases hP 2 with ⟨h2x0, h2x1, h2y0, h2y1, h2z0, _⟩
  rcases hP 3 with ⟨h3x0, _, h3y0, h3y1, h3z0, h3z1⟩
  refine ⟨((P 0).1.toNat, ((n : ℤ) - (P 1).1).toNat, ((n : ℤ) - (P 2).1).toNat, (P 3).1.toNat),
    ((P 0).2.1.toNat, (P 1).2.1.toNat, ((n : ℤ) - (P 2).2.1).toNat, ((n : ℤ) - (P 3).2.1).toNat),
    ((P 0).2.2.toNat, ((n : ℤ) - (P 1).2.2).toNat, (P 2).2.2.toNat, ((n : ℤ) - (P 3).2.2).toNat),
    by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, ?_⟩
  funext i
  match i with
  | 0 =>
    exact Prod.ext (Int.toNat_of_nonneg h0x0).symm
      (Prod.ext (Int.toNat_of_nonneg h0y0).symm (Int.toNat_of_nonneg h0z0).symm)
  | 1 =>
    have h1 : ((((n : ℤ) - (P 1).1).toNat : ℤ)) = (n : ℤ) - (P 1).1 :=
      Int.toNat_of_nonneg (by omega)
    have h3 : ((((n : ℤ) - (P 1).2.2).toNat : ℤ)) = (n : ℤ) - (P 1).2.2 :=
      Int.toNat_of_nonneg (by omega)
    exact Prod.ext (by dsimp [canonTet]; omega)
      (Prod.ext (Int.toNat_of_nonneg h1y0).symm (by dsimp [canonTet]; omega))
  | 2 =>
    have h1 : ((((n : ℤ) - (P 2).1).toNat : ℤ)) = (n : ℤ) - (P 2).1 :=
      Int.toNat_of_nonneg (by omega)
    have h2 : ((((n : ℤ) - (P 2).2.1).toNat : ℤ)) = (n : ℤ) - (P 2).2.1 :=
      Int.toNat_of_nonneg (by omega)
    exact Prod.ext (by dsimp [canonTet]; omega)
      (Prod.ext (by dsimp [canonTet]; omega) (Int.toNat_of_nonneg h2z0).symm)
  | 3 =>
    have h2 : ((((n : ℤ) - (P 3).2.1).toNat : ℤ)) = (n : ℤ) - (P 3).2.1 :=
      Int.toNat_of_nonneg (by omega)
    have h3 : ((((n : ℤ) - (P 3).2.2).toNat : ℤ)) = (n : ℤ) - (P 3).2.2 :=
      Int.toNat_of_nonneg (by omega)
    exact Prod.ext (Int.toNat_of_nonneg h3x0).symm
      (Prod.ext (by dsimp [canonTet]; omega) (by dsimp [canonTet]; omega))

/-- When a canonical triple `(canonX, canonY, canonZ)` appears with deficiency `a + b + c ≤ 3`
and `a ≥ b ≥ c`, any normalized volume `≥ 2n³ - 3n²` (`n ≥ 4`) belongs to `topTenValues n`. -/
lemma mem_topTen_of_canon_sorted {n : ℕ} (hn : 4 ≤ n) (P : Fin 4 → LatticePoint)
    (hP : ∀ i, InCube n (P i))
    {t₀ s₀ r₀ : Fin n}
    (hx₀ : xLevel n P t₀ = canonX) (hy₀ : yLevel n P s₀ = canonY) (hz₀ : zLevel n P r₀ = canonZ)
    (hsort1 : n - twoCount (yLevel n P) ≤ n - twoCount (xLevel n P))
    (hsort2 : n - twoCount (zLevel n P) ≤ n - twoCount (yLevel n P))
    (hsum : (n - twoCount (xLevel n P)) + (n - twoCount (yLevel n P)) +
      (n - twoCount (zLevel n P)) ≤ 3)
    (hge : volumeThreshold n ≤ sixVol (P 0) (P 1) (P 2) (P 3)) :
    sixVol (P 0) (P 1) (P 2) (P 3) ∈ topTenValues n := by
  obtain ⟨dx, dy, dz, hx1, hx2, hy2, hy3, hz1, hz3, rfl⟩ := exists_canonTet_of_inCube P hP
  have hx_card : ∀ t : Fin n,
      maskCard (xLevel n (canonTet n dx dy dz) t) = 2 ↔
        xLevel n (canonTet n dx dy dz) t = canonX := by
    intro t
    constructor
    · intro ht
      rcases le_total t t₀ with h | h
      · exact (mask_eq_of_le_of_card_two (xLevel_anti _ h) (by rw [hx₀]; rfl) ht).symm.trans hx₀
      · exact (mask_eq_of_le_of_card_two (xLevel_anti _ h) ht (by rw [hx₀]; rfl)).trans hx₀
    · intro ht; rw [ht]; rfl
  have hy_card : ∀ s : Fin n,
      maskCard (yLevel n (canonTet n dx dy dz) s) = 2 ↔
        yLevel n (canonTet n dx dy dz) s = canonY := by
    intro s
    constructor
    · intro hs
      rcases le_total s s₀ with h | h
      · exact (mask_eq_of_le_of_card_two (yLevel_anti _ h) (by rw [hy₀]; rfl) hs).symm.trans hy₀
      · exact (mask_eq_of_le_of_card_two (yLevel_anti _ h) hs (by rw [hy₀]; rfl)).trans hy₀
    · intro hs; rw [hs]; rfl
  have hz_card : ∀ r : Fin n,
      maskCard (zLevel n (canonTet n dx dy dz) r) = 2 ↔
        zLevel n (canonTet n dx dy dz) r = canonZ := by
    intro r
    constructor
    · intro hr
      rcases le_total r r₀ with h | h
      · exact (mask_eq_of_le_of_card_two (zLevel_anti _ h) (by rw [hz₀]; rfl) hr).symm.trans hz₀
      · exact (mask_eq_of_le_of_card_two (zLevel_anti _ h) hr (by rw [hz₀]; rfl)).trans hz₀
    · intro hr; rw [hr]; rfl
  have hx_lt : max dx.1 dx.2.2.2 < n - max dx.2.1 dx.2.2.1 := by
    have := (xLevel_canonTet_iff hx1 hx2 t₀).mp hx₀; omega
  have hy_lt : max dy.1 dy.2.1 < n - max dy.2.2.1 dy.2.2.2 := by
    have := (yLevel_canonTet_iff hy2 hy3 s₀).mp hy₀; omega
  have hz_lt : max dz.1 dz.2.2.1 < n - max dz.2.1 dz.2.2.2 := by
    have := (zLevel_canonTet_iff hz1 hz3 r₀).mp hz₀; omega
  have hcntX : twoCount (xLevel n (canonTet n dx dy dz)) =
      (n - max dx.2.1 dx.2.2.1) - max dx.1 dx.2.2.2 :=
    twoCount_eq_card_interval _ canonX hx_card (xLevel_canonTet_iff hx1 hx2)
      (le_of_lt hx_lt) (Nat.sub_le _ _)
  have hcntY : twoCount (yLevel n (canonTet n dx dy dz)) =
      (n - max dy.2.2.1 dy.2.2.2) - max dy.1 dy.2.1 :=
    twoCount_eq_card_interval _ canonY hy_card (yLevel_canonTet_iff hy2 hy3)
      (le_of_lt hy_lt) (Nat.sub_le _ _)
  have hcntZ : twoCount (zLevel n (canonTet n dx dy dz)) =
      (n - max dz.2.1 dz.2.2.2) - max dz.1 dz.2.2.1 :=
    twoCount_eq_card_interval _ canonZ hz_card (zLevel_canonTet_iff hz1 hz3)
      (le_of_lt hz_lt) (Nat.sub_le _ _)
  set a : ℕ := max dx.1 dx.2.2.2 + max dx.2.1 dx.2.2.1
  set b : ℕ := max dy.1 dy.2.1 + max dy.2.2.1 dy.2.2.2
  set c : ℕ := max dz.1 dz.2.2.1 + max dz.2.1 dz.2.2.2
  have ha_eq : a = n - twoCount (xLevel n (canonTet n dx dy dz)) := by
    rw [hcntX]; dsimp only [a]; omega
  have hb_eq : b = n - twoCount (yLevel n (canonTet n dx dy dz)) := by
    rw [hcntY]; dsimp only [b]; omega
  have hc_eq : c = n - twoCount (zLevel n (canonTet n dx dy dz)) := by
    rw [hcntZ]; dsimp only [c]; omega
  have hab : b ≤ a := by rw [ha_eq, hb_eq]; exact hsort1
  have hbc : c ≤ b := by rw [hb_eq, hc_eq]; exact hsort2
  have habc : a + b + c ≤ 3 := by rw [ha_eq, hb_eq, hc_eq]; exact hsum
  exact canonTet_mem_topTen_of_deficiency_le_three hn
    (a := a) (b := b) (c := c) rfl rfl rfl hab hbc habc hge

/-- Swap `x` and `y` together with vertex swap `(1 3)`, preserving `(canonX, canonY, canonZ)`
and swapping `(twoCount xLevel, twoCount yLevel)`. -/
private lemma swapXY_canon {n : ℕ} (P : Fin 4 → LatticePoint)
    (hP : ∀ i, InCube n (P i))
    {t₀ s₀ r₀ : Fin n}
    (hx₀ : xLevel n P t₀ = canonX) (hy₀ : yLevel n P s₀ = canonY)
    (hz₀ : zLevel n P r₀ = canonZ) :
    let Q : Fin 4 → LatticePoint := fun i => swapXY (P (Equiv.swap 1 3 i))
    (∀ i, InCube n (Q i)) ∧
    sixVol (Q 0) (Q 1) (Q 2) (Q 3) = sixVol (P 0) (P 1) (P 2) (P 3) ∧
    xLevel n Q s₀ = canonX ∧ yLevel n Q t₀ = canonY ∧ zLevel n Q r₀ = canonZ ∧
    twoCount (xLevel n Q) = twoCount (yLevel n P) ∧
    twoCount (yLevel n Q) = twoCount (xLevel n P) ∧
    twoCount (zLevel n Q) = twoCount (zLevel n P) := by
  intro Q
  have hQcube : ∀ i, InCube n (Q i) := fun i => inCube_swapXY (hP _)
  have hQvol : sixVol (Q 0) (Q 1) (Q 2) (Q 3) = sixVol (P 0) (P 1) (P 2) (P 3) := by
    dsimp only [Q]
    rw [sixVol_swapXY, sixVol_permute]
  have hxQ : ∀ t, xLevel n Q t = fun i => yLevel n P t (Equiv.swap 1 3 i) := by
    intro t; funext i; rfl
  have hyQ : ∀ s, yLevel n Q s = fun i => xLevel n P s (Equiv.swap 1 3 i) := by
    intro s; funext i; rfl
  have hzQ : ∀ r, zLevel n Q r = fun i => zLevel n P r (Equiv.swap 1 3 i) := by
    intro r; funext i; rfl
  refine ⟨hQcube, hQvol, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxQ, hy₀]; funext i; fin_cases i <;> decide
  · rw [hyQ, hx₀]; funext i; fin_cases i <;> decide
  · rw [hzQ, hz₀]; funext i; fin_cases i <;> decide
  · unfold twoCount; simp_rw [hxQ, maskCard_comp_perm]
  · unfold twoCount; simp_rw [hyQ, maskCard_comp_perm]
  · unfold twoCount; simp_rw [hzQ, maskCard_comp_perm]

/-- Swap `y` and `z` together with vertex swap `(1 2)`, preserving `(canonX, canonY, canonZ)`
and swapping `(twoCount yLevel, twoCount zLevel)`. -/
private lemma swapYZ_canon {n : ℕ} (P : Fin 4 → LatticePoint)
    (hP : ∀ i, InCube n (P i))
    {t₀ s₀ r₀ : Fin n}
    (hx₀ : xLevel n P t₀ = canonX) (hy₀ : yLevel n P s₀ = canonY)
    (hz₀ : zLevel n P r₀ = canonZ) :
    let Q : Fin 4 → LatticePoint := fun i => swapYZ (P (Equiv.swap 1 2 i))
    (∀ i, InCube n (Q i)) ∧
    sixVol (Q 0) (Q 1) (Q 2) (Q 3) = sixVol (P 0) (P 1) (P 2) (P 3) ∧
    xLevel n Q t₀ = canonX ∧ yLevel n Q r₀ = canonY ∧ zLevel n Q s₀ = canonZ ∧
    twoCount (xLevel n Q) = twoCount (xLevel n P) ∧
    twoCount (yLevel n Q) = twoCount (zLevel n P) ∧
    twoCount (zLevel n Q) = twoCount (yLevel n P) := by
  intro Q
  have hQcube : ∀ i, InCube n (Q i) := fun i => inCube_swapYZ (hP _)
  have hQvol : sixVol (Q 0) (Q 1) (Q 2) (Q 3) = sixVol (P 0) (P 1) (P 2) (P 3) := by
    dsimp only [Q]
    rw [sixVol_swapYZ, sixVol_permute]
  have hxQ : ∀ t, xLevel n Q t = fun i => xLevel n P t (Equiv.swap 1 2 i) := by
    intro t; funext i; rfl
  have hyQ : ∀ s, yLevel n Q s = fun i => zLevel n P s (Equiv.swap 1 2 i) := by
    intro s; funext i; rfl
  have hzQ : ∀ r, zLevel n Q r = fun i => yLevel n P r (Equiv.swap 1 2 i) := by
    intro r; funext i; rfl
  refine ⟨hQcube, hQvol, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxQ, hx₀]; funext i; fin_cases i <;> decide
  · rw [hyQ, hz₀]; funext i; fin_cases i <;> decide
  · rw [hzQ, hy₀]; funext i; fin_cases i <;> decide
  · unfold twoCount; simp_rw [hxQ, maskCard_comp_perm]
  · unfold twoCount; simp_rw [hyQ, maskCard_comp_perm]
  · unfold twoCount; simp_rw [hzQ, maskCard_comp_perm]

/-- Sort the three axis deficiencies `a ≥ b ≥ c` via at most three canonical axis swaps. -/
private lemma mem_topTen_of_canon {n : ℕ} (hn : 4 ≤ n) (P : Fin 4 → LatticePoint)
    (hP : ∀ i, InCube n (P i))
    {t₀ s₀ r₀ : Fin n}
    (hx₀ : xLevel n P t₀ = canonX) (hy₀ : yLevel n P s₀ = canonY)
    (hz₀ : zLevel n P r₀ = canonZ)
    (hsum : (n - twoCount (xLevel n P)) + (n - twoCount (yLevel n P)) +
      (n - twoCount (zLevel n P)) ≤ 3)
    (hge : volumeThreshold n ≤ sixVol (P 0) (P 1) (P 2) (P 3)) :
    sixVol (P 0) (P 1) (P 2) (P 3) ∈ topTenValues n := by
  have hstep1 :
      ∃ Q : Fin 4 → LatticePoint, ∃ t₁ s₁ r₁ : Fin n,
        (∀ i, InCube n (Q i)) ∧
        sixVol (Q 0) (Q 1) (Q 2) (Q 3) = sixVol (P 0) (P 1) (P 2) (P 3) ∧
        xLevel n Q t₁ = canonX ∧ yLevel n Q s₁ = canonY ∧ zLevel n Q r₁ = canonZ ∧
        n - twoCount (zLevel n Q) ≤ n - twoCount (yLevel n Q) ∧
        (n - twoCount (xLevel n Q)) + (n - twoCount (yLevel n Q)) +
          (n - twoCount (zLevel n Q)) ≤ 3 := by
    by_cases hbc : n - twoCount (zLevel n P) ≤ n - twoCount (yLevel n P)
    · exact ⟨P, t₀, s₀, r₀, hP, rfl, hx₀, hy₀, hz₀, hbc, hsum⟩
    · obtain ⟨hQc, hQv, hQx, hQy, hQz, hcx, hcy, hcz⟩ := swapYZ_canon P hP hx₀ hy₀ hz₀
      exact ⟨_, t₀, r₀, s₀, hQc, hQv, hQx, hQy, hQz, by omega, by omega⟩
  rcases hstep1 with ⟨Q, t₁, s₁, r₁, hQc, hQv, hQx, hQy, hQz, hbc, hsumQ⟩
  by_cases hab : n - twoCount (yLevel n Q) ≤ n - twoCount (xLevel n Q)
  · rw [← hQv]
    exact mem_topTen_of_canon_sorted hn Q hQc hQx hQy hQz hab hbc hsumQ (hQv ▸ hge)
  · let R : Fin 4 → LatticePoint := fun i => swapXY (Q (Equiv.swap 1 3 i))
    obtain ⟨hRc, hRv, hRx, hRy, hRz, hrx, hry, hrz⟩ := swapXY_canon Q hQc hQx hQy hQz
    have hrx' : twoCount (xLevel n R) = twoCount (yLevel n Q) := hrx
    have hry' : twoCount (yLevel n R) = twoCount (xLevel n Q) := hry
    have hrz' : twoCount (zLevel n R) = twoCount (zLevel n Q) := hrz
    by_cases hbc' : n - twoCount (zLevel n R) ≤ n - twoCount (yLevel n R)
    · rw [← hQv, ← hRv]
      exact mem_topTen_of_canon_sorted hn R hRc hRx hRy hRz (by omega) hbc' (by omega)
        (by rw [hRv, hQv]; exact hge)
    · let S : Fin 4 → LatticePoint := fun i => swapYZ (R (Equiv.swap 1 2 i))
      obtain ⟨hSc, hSv, hSx, hSy, hSz, hsx, hsy, hsz⟩ := swapYZ_canon R hRc hRx hRy hRz
      have hsx' : twoCount (xLevel n S) = twoCount (xLevel n R) := hsx
      have hsy' : twoCount (yLevel n S) = twoCount (zLevel n R) := hsy
      have hsz' : twoCount (zLevel n S) = twoCount (yLevel n R) := hsz
      rw [← hQv, ← hRv, ← hSv]
      exact mem_topTen_of_canon_sorted hn S hSc hSx hSy hSz (by omega) (by omega) (by omega)
        (by rw [hSv, hRv, hQv]; exact hge)

/-- Unified deficiency-`≤ 3` classification for every `n ≥ 4`: any lattice tetrahedron with
a forced regular level triple `|binDet| = 2`, total deficiency `≤ 3`, and
`sixVol ≥ 2n³ - 3n²` reduces via cube reflections, `S₄` vertex relabeling to
`(canonX, canonY, canonZ)`, and canonical axis sorting to `sixVol ∈ topTenValues n`. -/
lemma mem_topTen_of_deficiency_le_three {n : ℕ} (hn : 4 ≤ n) (P : Fin 4 → LatticePoint)
    (hP : ∀ i, InCube n (P i))
    {t₀ s₀ r₀ : Fin n}
    (h2 : |binDet (xLevel n P t₀) (yLevel n P s₀) (zLevel n P r₀)| = 2)
    (hsum : (n - twoCount (xLevel n P)) + (n - twoCount (yLevel n P)) +
      (n - twoCount (zLevel n P)) ≤ 3)
    (hge : volumeThreshold n ≤ sixVol (P 0) (P 1) (P 2) (P 3)) :
    sixVol (P 0) (P 1) (P 2) (P 3) ∈ topTenValues n := by
  have hrx :
      ∃ P₁ : Fin 4 → LatticePoint, ∃ t₁ : Fin n,
        (∀ i, InCube n (P₁ i)) ∧
        sixVol (P₁ 0) (P₁ 1) (P₁ 2) (P₁ 3) = sixVol (P 0) (P 1) (P 2) (P 3) ∧
        xLevel n P₁ t₁ 0 = false ∧
        |binDet (xLevel n P₁ t₁) (yLevel n P₁ s₀) (zLevel n P₁ r₀)| = 2 ∧
        twoCount (xLevel n P₁) = twoCount (xLevel n P) ∧
        twoCount (yLevel n P₁) = twoCount (yLevel n P) ∧
        twoCount (zLevel n P₁) = twoCount (zLevel n P) := by
    by_cases h0 : xLevel n P t₀ 0 = true
    · let P₁ : Fin 4 → LatticePoint := fun i => reflectX n (P i)
      let t₁ : Fin n := ⟨n - 1 - t₀.1, by omega⟩
      have ht₁ : xLevel n P₁ t₁ = flipMask (xLevel n P t₀) := by
        rw [xLevel_reflectX P hP t₁]
        have hidx : (⟨n - 1 - t₁.1, by omega⟩ : Fin n) = t₀ := by
          apply Fin.ext; dsimp only [t₁]; omega
        rw [hidx]
      have hy₁ : yLevel n P₁ = yLevel n P := rfl
      have hz₁ : zLevel n P₁ = zLevel n P := rfl
      refine ⟨P₁, t₁, fun i => inCube_reflectX (hP i), sixVol_reflectX n _ _ _ _, ?_, ?_, ?_,
        congrArg twoCount hy₁, congrArg twoCount hz₁⟩
      · rw [ht₁]; simp [flipMask, h0]
      · rw [ht₁, hy₁, hz₁, binDet_flipX, abs_neg, h2]
      · have hxfunc : xLevel n P₁ =
            fun t : Fin n => flipMask (xLevel n P ⟨n - 1 - t.1, by omega⟩) :=
          funext (xLevel_reflectX P hP)
        rw [hxfunc, twoCount_flip_rev]
    · exact ⟨P, t₀, hP, rfl, Bool.eq_false_iff.mpr h0, h2, rfl, rfl, rfl⟩
  rcases hrx with ⟨P₁, t₁, hP₁, hvol₁, hx0, h2₁, hcx₁, hcy₁, hcz₁⟩
  have hry :
      ∃ P₂ : Fin 4 → LatticePoint, ∃ s₁ : Fin n,
        (∀ i, InCube n (P₂ i)) ∧
        sixVol (P₂ 0) (P₂ 1) (P₂ 2) (P₂ 3) = sixVol (P₁ 0) (P₁ 1) (P₁ 2) (P₁ 3) ∧
        xLevel n P₂ t₁ 0 = false ∧ yLevel n P₂ s₁ 0 = false ∧
        |binDet (xLevel n P₂ t₁) (yLevel n P₂ s₁) (zLevel n P₂ r₀)| = 2 ∧
        twoCount (xLevel n P₂) = twoCount (xLevel n P₁) ∧
        twoCount (yLevel n P₂) = twoCount (yLevel n P₁) ∧
        twoCount (zLevel n P₂) = twoCount (zLevel n P₁) := by
    by_cases h0 : yLevel n P₁ s₀ 0 = true
    · let P₂ : Fin 4 → LatticePoint := fun i => reflectY n (P₁ i)
      let s₁ : Fin n := ⟨n - 1 - s₀.1, by omega⟩
      have hs₁ : yLevel n P₂ s₁ = flipMask (yLevel n P₁ s₀) := by
        rw [yLevel_reflectY P₁ hP₁ s₁]
        have hidx : (⟨n - 1 - s₁.1, by omega⟩ : Fin n) = s₀ := by
          apply Fin.ext; dsimp only [s₁]; omega
        rw [hidx]
      have hx₂ : xLevel n P₂ = xLevel n P₁ := rfl
      have hz₂ : zLevel n P₂ = zLevel n P₁ := rfl
      refine ⟨P₂, s₁, fun i => inCube_reflectY (hP₁ i), sixVol_reflectY n _ _ _ _,
        hx₂ ▸ hx0, ?_, ?_, congrArg twoCount hx₂, ?_, congrArg twoCount hz₂⟩
      · rw [hs₁]; simp [flipMask, h0]
      · rw [hx₂, hs₁, hz₂, binDet_flipY, abs_neg, h2₁]
      · have hyfunc : yLevel n P₂ =
            fun s : Fin n => flipMask (yLevel n P₁ ⟨n - 1 - s.1, by omega⟩) :=
          funext (yLevel_reflectY P₁ hP₁)
        rw [hyfunc, twoCount_flip_rev]
    · exact ⟨P₁, s₀, hP₁, rfl, hx0, Bool.eq_false_iff.mpr h0, h2₁, rfl, rfl, rfl⟩
  rcases hry with ⟨P₂, s₁, hP₂, hvol₂, hx0₂, hy0₂, h2₂, hcx₂, hcy₂, hcz₂⟩
  have hrz :
      ∃ P₃ : Fin 4 → LatticePoint, ∃ r₁ : Fin n,
        (∀ i, InCube n (P₃ i)) ∧
        sixVol (P₃ 0) (P₃ 1) (P₃ 2) (P₃ 3) = sixVol (P₂ 0) (P₂ 1) (P₂ 2) (P₂ 3) ∧
        xLevel n P₃ t₁ 0 = false ∧ yLevel n P₃ s₁ 0 = false ∧ zLevel n P₃ r₁ 0 = false ∧
        |binDet (xLevel n P₃ t₁) (yLevel n P₃ s₁) (zLevel n P₃ r₁)| = 2 ∧
        twoCount (xLevel n P₃) = twoCount (xLevel n P₂) ∧
        twoCount (yLevel n P₃) = twoCount (yLevel n P₂) ∧
        twoCount (zLevel n P₃) = twoCount (zLevel n P₂) := by
    by_cases h0 : zLevel n P₂ r₀ 0 = true
    · let P₃ : Fin 4 → LatticePoint := fun i => reflectZ n (P₂ i)
      let r₁ : Fin n := ⟨n - 1 - r₀.1, by omega⟩
      have hr₁ : zLevel n P₃ r₁ = flipMask (zLevel n P₂ r₀) := by
        rw [zLevel_reflectZ P₂ hP₂ r₁]
        have hidx : (⟨n - 1 - r₁.1, by omega⟩ : Fin n) = r₀ := by
          apply Fin.ext; dsimp only [r₁]; omega
        rw [hidx]
      have hx₃ : xLevel n P₃ = xLevel n P₂ := rfl
      have hy₃ : yLevel n P₃ = yLevel n P₂ := rfl
      refine ⟨P₃, r₁, fun i => inCube_reflectZ (hP₂ i), sixVol_reflectZ n _ _ _ _,
        hx₃ ▸ hx0₂, hy₃ ▸ hy0₂, ?_, ?_, congrArg twoCount hx₃, congrArg twoCount hy₃, ?_⟩
      · rw [hr₁]; simp [flipMask, h0]
      · rw [hx₃, hy₃, hr₁, binDet_flipZ, abs_neg, h2₂]
      · have hzfunc : zLevel n P₃ =
            fun r : Fin n => flipMask (zLevel n P₂ ⟨n - 1 - r.1, by omega⟩) :=
          funext (zLevel_reflectZ P₂ hP₂)
        rw [hzfunc, twoCount_flip_rev]
    · exact ⟨P₂, r₀, hP₂, rfl, hx0₂, hy0₂, Bool.eq_false_iff.mpr h0, h2₂, rfl, rfl, rfl⟩
  rcases hrz with ⟨P₃, r₁, hP₃, hvol₃, hx0₃, hy0₃, hz0₃, h2₃, hcx₃, hcy₃, hcz₃⟩
  obtain ⟨σ, hσx, hσy, hσz⟩ := exists_perm_to_canon hx0₃ hy0₃ hz0₃ h2₃
  let P₄ : Fin 4 → LatticePoint := fun i => P₃ (σ i)
  have hP₄ : ∀ i, InCube n (P₄ i) := fun i => hP₃ (σ i)
  have hvol₄ : sixVol (P₄ 0) (P₄ 1) (P₄ 2) (P₄ 3) = sixVol (P 0) (P 1) (P 2) (P 3) := by
    dsimp only [P₄]
    rw [sixVol_permute, hvol₃, hvol₂, hvol₁]
  have hcx₄ : twoCount (xLevel n P₄) = twoCount (xLevel n P) := by
    have : twoCount (xLevel n P₄) = twoCount (xLevel n P₃) := by
      unfold twoCount
      simp_rw [show ∀ t, xLevel n P₄ t = fun i => xLevel n P₃ t (σ i) from fun _ => rfl,
        maskCard_comp_perm]
    omega
  have hcy₄ : twoCount (yLevel n P₄) = twoCount (yLevel n P) := by
    have : twoCount (yLevel n P₄) = twoCount (yLevel n P₃) := by
      unfold twoCount
      simp_rw [show ∀ s, yLevel n P₄ s = fun i => yLevel n P₃ s (σ i) from fun _ => rfl,
        maskCard_comp_perm]
    omega
  have hcz₄ : twoCount (zLevel n P₄) = twoCount (zLevel n P) := by
    have : twoCount (zLevel n P₄) = twoCount (zLevel n P₃) := by
      unfold twoCount
      simp_rw [show ∀ r, zLevel n P₄ r = fun i => zLevel n P₃ r (σ i) from fun _ => rfl,
        maskCard_comp_perm]
    omega
  rw [← hvol₄]
  exact mem_topTen_of_canon hn P₄ hP₄ hσx hσy hσz (by omega) (hvol₄.symm ▸ hge)

/-- Existence of a `|binDet| = 2` triple whenever `sixVol > n³`. -/
lemma exists_regular_level_of_gt_cube {n : ℕ} (P : Fin 4 → LatticePoint)
    (hP : ∀ i, InCube n (P i))
    (hgt : (n : ℤ) ^ 3 < sixVol (P 0) (P 1) (P 2) (P 3)) :
    ∃ t₀ s₀ r₀ : Fin n, |binDet (xLevel n P t₀) (yLevel n P s₀) (zLevel n P r₀)| = 2 := by
  by_contra hno
  push Not at hno
  have hle1 : ∀ t s r : Fin n, |binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)| ≤ 1 := by
    intro t s r
    have h2 := abs_binDet_le_two (xLevel n P t) (yLevel n P s) (zLevel n P r)
    have hne := hno t s r
    omega
  have hbound : sixVol (P 0) (P 1) (P 2) (P 3) ≤ (n : ℤ) ^ 3 := by
    rw [sixVol, signedSixVol_eq_levelSum P hP]
    have habs :
        |∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
            binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)| ≤
          ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
            |binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ => ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    refine le_trans habs ?_
    have hsum :
        ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n,
          |binDet (xLevel n P t) (yLevel n P s) (zLevel n P r)| ≤
        ∑ _t : Fin n, ∑ _s : Fin n, ∑ _r : Fin n, (1 : ℤ) :=
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ =>
        Finset.sum_le_sum fun r _ => hle1 t s r
    refine le_trans hsum ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (n : ℤ) * ((n : ℤ) * (n : ℤ)) = (n : ℤ) ^ 3 := by ring
    linarith
  linarith

/-- Claim C3: For all `n ≥ 5`, every achievable normalized volume `v ≥ 2n³ - 3n²` lies in
`topTenValues n`. -/
theorem achievable_ge_threshold_mem_topTen (n : ℕ) (hn : 5 ≤ n) (v : ℤ)
    (hv : IsAchievableSixVol n v) (hge : volumeThreshold n ≤ v) :
    v ∈ topTenValues n := by
  rcases hv with ⟨p₀, p₁, p₂, p₃, h0, h1, h2, h3, rfl⟩
  let P : Fin 4 → LatticePoint := ![p₀, p₁, p₂, p₃]
  have hP : ∀ i, InCube n (P i) := by intro i; fin_cases i <;> assumption
  have hvol : sixVol (P 0) (P 1) (P 2) (P 3) = sixVol p₀ p₁ p₂ p₃ := rfl
  rw [← hvol] at hge ⊢
  have hni : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hgt : (n : ℤ) ^ 3 < sixVol (P 0) (P 1) (P 2) (P 3) := by
    rw [volumeThreshold] at hge
    nlinarith
  obtain ⟨t₀, s₀, r₀, hreg⟩ := exists_regular_level_of_gt_cube P hP hgt
  by_cases hsum :
      (n - twoCount (xLevel n P)) + (n - twoCount (yLevel n P)) +
        (n - twoCount (zLevel n P)) ≤ 3
  · exact mem_topTen_of_deficiency_le_three (by omega) P hP hreg hsum hge
  · exfalso
    have hbound := sixVol_le_cube_add_prod P hP
    have hpx := twoCount_le (xLevel n P)
    have hpy := twoCount_le (yLevel n P)
    have hpz := twoCount_le (zLevel n P)
    have hprod := prod_le_of_sum_ge_four (n := n)
      (a := n - twoCount (xLevel n P)) (b := n - twoCount (yLevel n P))
      (c := n - twoCount (zLevel n P)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hax : n - (n - twoCount (xLevel n P)) = twoCount (xLevel n P) := by omega
    have hay : n - (n - twoCount (yLevel n P)) = twoCount (yLevel n P) := by omega
    have haz : n - (n - twoCount (zLevel n P)) = twoCount (zLevel n P) := by omega
    rw [hax, hay, haz] at hprod
    rw [volumeThreshold] at hge
    nlinarith

/-- Claim C4: Main classification theorem for all `n ≥ 5`. -/
theorem ten_largest_volumes_classification (n : ℕ) (hn : 5 ≤ n) :
    (∀ v : ℤ, (IsAchievableSixVol n v ∧ volumeThreshold n ≤ v) ↔ v ∈ topTenValues n) ∧
    (topTenValues n).card = 10 ∧
    (topTenList n).Pairwise (· > ·) := by
  obtain ⟨hpw, hcard, hge⟩ := topTenList_strictly_decreasing_and_card n (by omega)
  refine ⟨fun v => ⟨fun ⟨hv, hthresh⟩ => achievable_ge_threshold_mem_topTen n hn v hv hthresh,
    fun hv => ⟨topTenValues_achievable n (by omega) v hv, hge v hv⟩⟩, hcard, hpw⟩

/-- Claim C5: Sharpness at `n = 4`: the achievable normalized volumes `≥ 80` form an exact
11-element set consisting of `topTenValues 4` together with `82`. -/
theorem sharpness_at_four :
    (∀ v : ℤ,
      (IsAchievableSixVol 4 v ∧ volumeThreshold 4 ≤ v) ↔
        v ∈ insert (82 : ℤ) (topTenValues 4)) ∧
    (82 : ℤ) ∉ topTenValues 4 ∧
    (insert (82 : ℤ) (topTenValues 4)).card = 11 ∧
    volumeThreshold 4 ≤ 82 ∧
    IsAchievableSixVol 4 82 := by
  have h82_not : (82 : ℤ) ∉ topTenValues 4 := by decide
  have h80_mem : (80 : ℤ) ∈ topTenValues 4 := by decide
  have h81_mem : (81 : ℤ) ∈ topTenValues 4 := by decide
  obtain ⟨_, hcard4, hge4⟩ := topTenList_strictly_decreasing_and_card 4 le_rfl
  have hcard11 : (insert (82 : ℤ) (topTenValues 4)).card = 11 := by
    rw [Finset.card_insert_of_notMem h82_not, hcard4]
  have h82_ge : volumeThreshold 4 ≤ 82 := by norm_num [volumeThreshold]
  have hiff : ∀ v : ℤ,
      (IsAchievableSixVol 4 v ∧ volumeThreshold 4 ≤ v) ↔
        v ∈ insert (82 : ℤ) (topTenValues 4) := by
    intro v
    constructor
    · rintro ⟨⟨p₀, p₁, p₂, p₃, h0, h1, h2, h3, rfl⟩, hge⟩
      let P : Fin 4 → LatticePoint := ![p₀, p₁, p₂, p₃]
      have hP : ∀ i, InCube 4 (P i) := by intro i; fin_cases i <;> assumption
      have hvol : sixVol (P 0) (P 1) (P 2) (P 3) = sixVol p₀ p₁ p₂ p₃ := rfl
      rw [← hvol] at hge ⊢
      have hgt : ((4 : ℕ) : ℤ) ^ 3 < sixVol (P 0) (P 1) (P 2) (P 3) := by
        norm_num [volumeThreshold] at hge
        omega
      obtain ⟨t₀, s₀, r₀, hreg⟩ := exists_regular_level_of_gt_cube P hP hgt
      by_cases hsum :
          (4 - twoCount (xLevel 4 P)) + (4 - twoCount (yLevel 4 P)) +
            (4 - twoCount (zLevel 4 P)) ≤ 3
      · exact Finset.mem_insert_of_mem
          (mem_topTen_of_deficiency_le_three le_rfl P hP hreg hsum hge)
      · have hbound := sixVol_le_cube_add_prod P hP
        have hpx := twoCount_le (xLevel 4 P)
        have hpy := twoCount_le (yLevel 4 P)
        have hpz := twoCount_le (zLevel 4 P)
        have hprod := prod_le_of_sum_ge_four (n := 4)
          (a := 4 - twoCount (xLevel 4 P)) (b := 4 - twoCount (yLevel 4 P))
          (c := 4 - twoCount (zLevel 4 P)) le_rfl (by omega) (by omega) (by omega) (by omega)
        have hax : 4 - (4 - twoCount (xLevel 4 P)) = twoCount (xLevel 4 P) := by omega
        have hay : 4 - (4 - twoCount (yLevel 4 P)) = twoCount (yLevel 4 P) := by omega
        have haz : 4 - (4 - twoCount (zLevel 4 P)) = twoCount (zLevel 4 P) := by omega
        rw [hax, hay, haz] at hprod
        norm_num [volumeThreshold] at hge hprod hbound
        have hle82 : sixVol (P 0) (P 1) (P 2) (P 3) ≤ 82 := by omega
        have hcases : sixVol (P 0) (P 1) (P 2) (P 3) = 80 ∨
            sixVol (P 0) (P 1) (P 2) (P 3) = 81 ∨
            sixVol (P 0) (P 1) (P 2) (P 3) = 82 := by omega
        rcases hcases with h80 | h81 | h82
        · rw [h80]; exact Finset.mem_insert_of_mem h80_mem
        · rw [h81]; exact Finset.mem_insert_of_mem h81_mem
        · rw [h82]; exact Finset.mem_insert_self _ _
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact ⟨isAchievableSixVol_four_82, h82_ge⟩
      · exact ⟨topTenValues_achievable 4 (by omega) v hv', hge4 v hv'⟩
  exact ⟨hiff, h82_not, hcard11, h82_ge, isAchievableSixVol_four_82⟩

end LatticeTetrahedraVolumes
