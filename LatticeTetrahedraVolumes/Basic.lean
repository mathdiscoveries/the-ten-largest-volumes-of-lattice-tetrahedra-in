/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LatticeTetrahedraVolumes.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Determinant Identities, Symmetries, and Distinct Vertices at Positive Volume

Proves Claim `C0` (`signedSixVol_identities_and_nondegenerate`) together with cube-preserving
coordinate reflections and axis swaps used in the volume classification.
-/

@[expose] public section

namespace LatticeTetrahedraVolumes

/-- Pointwise description of the entries of `homogMatrix`. -/
lemma homogMatrix_apply (P : Fin 4 → LatticePoint) (i j : Fin 4) :
    homogMatrix (P 0) (P 1) (P 2) (P 3) i j =
      match j with
      | 0 => 1
      | 1 => (P i).1
      | 2 => (P i).2.1
      | 3 => (P i).2.2 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `signedSixVol` equals the `3 × 3` determinant of the edge-vector matrix. -/
theorem signedSixVol_eq_det_edgeMatrix (p₀ p₁ p₂ p₃ : LatticePoint) :
    signedSixVol p₀ p₁ p₂ p₃ = Matrix.det (edgeMatrix p₀ p₁ p₂ p₃) := by
  rw [Matrix.det_fin_three]
  simp [signedSixVol, edgeMatrix]
  ring

/-- `signedSixVol` equals the `4 × 4` determinant of the homogeneous coordinate matrix. -/
theorem signedSixVol_eq_det_homogMatrix (p₀ p₁ p₂ p₃ : LatticePoint) :
    signedSixVol p₀ p₁ p₂ p₃ = Matrix.det (homogMatrix p₀ p₁ p₂ p₃) := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [signedSixVol, homogMatrix, Fin.succAbove]
  ring

/-- `sixVol` is invariant under every permutation of the four vertices. -/
theorem sixVol_permute (P : Fin 4 → LatticePoint) (σ : Equiv.Perm (Fin 4)) :
    sixVol (P (σ 0)) (P (σ 1)) (P (σ 2)) (P (σ 3)) =
      sixVol (P 0) (P 1) (P 2) (P 3) := by
  have hsub :
      homogMatrix (P (σ 0)) (P (σ 1)) (P (σ 2)) (P (σ 3)) =
        (homogMatrix (P 0) (P 1) (P 2) (P 3)).submatrix σ id := by
    ext i j
    rw [Matrix.submatrix_apply, id_eq,
      homogMatrix_apply (fun k => P (σ k)) i j, homogMatrix_apply P (σ i) j]
  rw [sixVol, sixVol, signedSixVol_eq_det_homogMatrix, signedSixVol_eq_det_homogMatrix,
    hsub, Matrix.det_permute, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Positive normalized volume implies all four vertices are pairwise distinct. -/
theorem sixVol_pos_injective (P : Fin 4 → LatticePoint)
    (hpos : 0 < sixVol (P 0) (P 1) (P 2) (P 3)) :
    Function.Injective P := by
  intro i j hij
  by_contra hne
  have hrow :
      homogMatrix (P 0) (P 1) (P 2) (P 3) i = homogMatrix (P 0) (P 1) (P 2) (P 3) j := by
    ext k
    rw [homogMatrix_apply, homogMatrix_apply, hij]
  have hdet : Matrix.det (homogMatrix (P 0) (P 1) (P 2) (P 3)) = 0 :=
    Matrix.det_zero_of_row_eq hne hrow
  rw [sixVol, signedSixVol_eq_det_homogMatrix, hdet, abs_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Claim C0: The two determinant identities for `signedSixVol`, invariance of `sixVol` under every
permutation of the four vertices, and pairwise distinct vertices whenever `sixVol` is positive. -/
theorem signedSixVol_identities_and_nondegenerate :
    (∀ p₀ p₁ p₂ p₃ : LatticePoint,
      signedSixVol p₀ p₁ p₂ p₃ = Matrix.det (edgeMatrix p₀ p₁ p₂ p₃)) ∧
    (∀ p₀ p₁ p₂ p₃ : LatticePoint,
      signedSixVol p₀ p₁ p₂ p₃ = Matrix.det (homogMatrix p₀ p₁ p₂ p₃)) ∧
    (∀ (P : Fin 4 → LatticePoint) (σ : Equiv.Perm (Fin 4)),
      sixVol (P (σ 0)) (P (σ 1)) (P (σ 2)) (P (σ 3)) =
        sixVol (P 0) (P 1) (P 2) (P 3)) ∧
    (∀ (P : Fin 4 → LatticePoint),
      0 < sixVol (P 0) (P 1) (P 2) (P 3) → Function.Injective P) :=
  ⟨signedSixVol_eq_det_edgeMatrix, signedSixVol_eq_det_homogMatrix,
   sixVol_permute, sixVol_pos_injective⟩

/-! ### Cube-Preserving Reflections and Coordinate Swaps -/

/-- Reflect the `x`-coordinate across `n / 2`. -/
def reflectX (n : ℕ) (p : LatticePoint) : LatticePoint := ((n : ℤ) - p.1, p.2.1, p.2.2)

/-- Reflect the `y`-coordinate across `n / 2`. -/
def reflectY (n : ℕ) (p : LatticePoint) : LatticePoint := (p.1, (n : ℤ) - p.2.1, p.2.2)

/-- Reflect the `z`-coordinate across `n / 2`. -/
def reflectZ (n : ℕ) (p : LatticePoint) : LatticePoint := (p.1, p.2.1, (n : ℤ) - p.2.2)

/-- Swap the `x`- and `y`-coordinates. -/
def swapXY (p : LatticePoint) : LatticePoint := (p.2.1, p.1, p.2.2)

/-- Swap the `y`- and `z`-coordinates. -/
def swapYZ (p : LatticePoint) : LatticePoint := (p.1, p.2.2, p.2.1)

lemma inCube_reflectX {n : ℕ} {p : LatticePoint} (hp : InCube n p) : InCube n (reflectX n p) := by
  rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only [InCube, reflectX]
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

lemma inCube_reflectY {n : ℕ} {p : LatticePoint} (hp : InCube n p) : InCube n (reflectY n p) := by
  rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only [InCube, reflectY]
  exact ⟨h1, h2, by omega, by omega, h5, h6⟩

lemma inCube_reflectZ {n : ℕ} {p : LatticePoint} (hp : InCube n p) : InCube n (reflectZ n p) := by
  rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only [InCube, reflectZ]
  exact ⟨h1, h2, h3, h4, by omega, by omega⟩

lemma inCube_swapXY {n : ℕ} {p : LatticePoint} (hp : InCube n p) : InCube n (swapXY p) := by
  rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h3, h4, h1, h2, h5, h6⟩

lemma inCube_swapYZ {n : ℕ} {p : LatticePoint} (hp : InCube n p) : InCube n (swapYZ p) := by
  rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h5, h6, h3, h4⟩

lemma signedSixVol_reflectX (n : ℕ) (p₀ p₁ p₂ p₃ : LatticePoint) :
    signedSixVol (reflectX n p₀) (reflectX n p₁) (reflectX n p₂) (reflectX n p₃) =
      -signedSixVol p₀ p₁ p₂ p₃ := by
  simp only [signedSixVol, reflectX]
  ring

lemma signedSixVol_reflectY (n : ℕ) (p₀ p₁ p₂ p₃ : LatticePoint) :
    signedSixVol (reflectY n p₀) (reflectY n p₁) (reflectY n p₂) (reflectY n p₃) =
      -signedSixVol p₀ p₁ p₂ p₃ := by
  simp only [signedSixVol, reflectY]
  ring

lemma signedSixVol_reflectZ (n : ℕ) (p₀ p₁ p₂ p₃ : LatticePoint) :
    signedSixVol (reflectZ n p₀) (reflectZ n p₁) (reflectZ n p₂) (reflectZ n p₃) =
      -signedSixVol p₀ p₁ p₂ p₃ := by
  simp only [signedSixVol, reflectZ]
  ring

lemma signedSixVol_swapXY (p₀ p₁ p₂ p₃ : LatticePoint) :
    signedSixVol (swapXY p₀) (swapXY p₁) (swapXY p₂) (swapXY p₃) =
      -signedSixVol p₀ p₁ p₂ p₃ := by
  simp only [signedSixVol, swapXY]
  ring

lemma signedSixVol_swapYZ (p₀ p₁ p₂ p₃ : LatticePoint) :
    signedSixVol (swapYZ p₀) (swapYZ p₁) (swapYZ p₂) (swapYZ p₃) =
      -signedSixVol p₀ p₁ p₂ p₃ := by
  simp only [signedSixVol, swapYZ]
  ring

lemma sixVol_reflectX (n : ℕ) (p₀ p₁ p₂ p₃ : LatticePoint) :
    sixVol (reflectX n p₀) (reflectX n p₁) (reflectX n p₂) (reflectX n p₃) =
      sixVol p₀ p₁ p₂ p₃ := by
  rw [sixVol, signedSixVol_reflectX, abs_neg, sixVol]

lemma sixVol_reflectY (n : ℕ) (p₀ p₁ p₂ p₃ : LatticePoint) :
    sixVol (reflectY n p₀) (reflectY n p₁) (reflectY n p₂) (reflectY n p₃) =
      sixVol p₀ p₁ p₂ p₃ := by
  rw [sixVol, signedSixVol_reflectY, abs_neg, sixVol]

lemma sixVol_reflectZ (n : ℕ) (p₀ p₁ p₂ p₃ : LatticePoint) :
    sixVol (reflectZ n p₀) (reflectZ n p₁) (reflectZ n p₂) (reflectZ n p₃) =
      sixVol p₀ p₁ p₂ p₃ := by
  rw [sixVol, signedSixVol_reflectZ, abs_neg, sixVol]

lemma sixVol_swapXY (p₀ p₁ p₂ p₃ : LatticePoint) :
    sixVol (swapXY p₀) (swapXY p₁) (swapXY p₂) (swapXY p₃) = sixVol p₀ p₁ p₂ p₃ := by
  rw [sixVol, signedSixVol_swapXY, abs_neg, sixVol]

lemma sixVol_swapYZ (p₀ p₁ p₂ p₃ : LatticePoint) :
    sixVol (swapYZ p₀) (swapYZ p₁) (swapYZ p₂) (swapYZ p₃) = sixVol p₀ p₁ p₂ p₃ := by
  rw [sixVol, signedSixVol_swapYZ, abs_neg, sixVol]

end LatticeTetrahedraVolumes
