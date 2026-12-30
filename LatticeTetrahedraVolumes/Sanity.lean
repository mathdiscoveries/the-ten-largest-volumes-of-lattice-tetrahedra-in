/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
import Mathlib.Tactic.NormNum

/-!
# Specification Sanity Checks for `LatticeTetrahedraVolumes`

Imports `Challenge` (never `Defs` or `Solution`) and provides:
1. Six nonvacuity examples (`*_nonvacuous`) for the compared theorems in `comparator.json`.
   These comprise four binder-inhabitation checks (`C1`–`C4`), a positive-volume example (`C0`)
   and an example attaining `82` (`C5`).
2. Separate standalone affirmative and negative sanity tests covering every project-local
   definition in `Challenge.lean`.
-/

@[expose] public section

namespace LatticeTetrahedraVolumes.Sanity

/-! ### Nonvacuity Examples (`C0`–`C5`) -/

/-- Witness for `C0` (`signedSixVol_identities_and_nondegenerate`): explicit non-degenerate
regular tetrahedron in `{0, 1}³` with `sixVol = 2 > 0`. -/
theorem signedSixVol_identities_and_nondegenerate_nonvacuous :
    ∃ (p₀ p₁ p₂ p₃ : LatticePoint) (_ : 0 < sixVol p₀ p₁ p₂ p₃), True :=
  ⟨(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1), by norm_num [sixVol, signedSixVol], trivial⟩

/-- Witness for `C1` (`topTenList_strictly_decreasing_and_card`): `n = 5` satisfies `4 ≤ n`. -/
theorem topTenList_strictly_decreasing_and_card_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n), True :=
  ⟨5, by norm_num, trivial⟩

/-- Witness for `C2` (`topTenValues_achievable`): `n = 5` satisfies `2 ≤ n` and `250 ∈ topTenValues 5`. -/
theorem topTenValues_achievable_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (v : ℤ) (_ : v ∈ topTenValues n), True :=
  ⟨5, by norm_num, 250, by decide, trivial⟩

/-- Witness for `C3` (`achievable_ge_threshold_mem_topTen`): `n = 5, v = 250` satisfies all hypotheses. -/
theorem achievable_ge_threshold_mem_topTen_nonvacuous :
    ∃ (n : ℕ) (_ : 5 ≤ n) (v : ℤ) (_ : IsAchievableSixVol n v) (_ : volumeThreshold n ≤ v),
      True := by
  refine ⟨5, by norm_num, 250, ?_, by norm_num [volumeThreshold], trivial⟩
  refine ⟨(0, 0, 0), (5, 5, 0), (5, 0, 5), (0, 5, 5), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num [sixVol, signedSixVol]

/-- Witness for `C4` (`ten_largest_volumes_classification`): `n = 5` satisfies `5 ≤ n`. -/
theorem ten_largest_volumes_classification_nonvacuous :
    ∃ (n : ℕ) (_ : 5 ≤ n), True :=
  ⟨5, by norm_num, trivial⟩

/-- Witness for `C5` (`sharpness_at_four`): explicit tetrahedron in `{0, ..., 4}³` achieving `82 ≥ 80`. -/
theorem sharpness_at_four_nonvacuous :
    ∃ (v : ℤ) (_ : IsAchievableSixVol 4 v) (_ : volumeThreshold 4 ≤ v)
      (_ : v ∉ topTenValues 4), True := by
  refine ⟨82, ?_, by norm_num [volumeThreshold], by decide, trivial⟩
  refine ⟨(0, 0, 1), (4, 0, 4), (4, 3, 0), (2, 4, 4), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num [sixVol, signedSixVol]

/-! ### Standalone Affirmative and Negative Definition Tests -/

theorem sanity_inCube_pos : InCube 5 (0, 3, 5) := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem sanity_inCube_neg_high : ¬ InCube 5 (0, 6, 5) := by
  intro h; dsimp only [InCube] at h; omega

theorem sanity_inCube_neg_low : ¬ InCube 5 (-1, 0, 0) := by
  intro h; dsimp only [InCube] at h; omega

theorem sanity_edgeMatrix_pos :
    edgeMatrix (1, 2, 3) (2, 2, 3) (1, 5, 3) (1, 2, 7) 0 0 = 1 := by
  norm_num [edgeMatrix]

theorem sanity_edgeMatrix_neg :
    edgeMatrix (1, 2, 3) (2, 2, 3) (1, 5, 3) (1, 2, 7) 0 0 ≠ 2 := by
  norm_num [edgeMatrix]

theorem sanity_homogMatrix_pos :
    homogMatrix (1, 2, 3) (4, 5, 6) (7, 8, 9) (0, 1, 2) 1 2 = 5 := by
  norm_num [homogMatrix]

theorem sanity_homogMatrix_neg :
    homogMatrix (1, 2, 3) (4, 5, 6) (7, 8, 9) (0, 1, 2) 0 0 ≠ 0 := by
  norm_num [homogMatrix]

theorem sanity_signedSixVol_pos :
    signedSixVol (0, 0, 0) (1, 0, 0) (0, 1, 0) (0, 0, 1) = 1 := by
  norm_num [signedSixVol]

theorem sanity_signedSixVol_neg_orientation :
    signedSixVol (0, 0, 0) (0, 1, 0) (1, 0, 0) (0, 0, 1) ≠ 1 := by
  norm_num [signedSixVol]

theorem sanity_sixVol_pos :
    sixVol (0, 0, 0) (0, 1, 0) (1, 0, 0) (0, 0, 1) = 1 := by
  norm_num [sixVol, signedSixVol]

theorem sanity_sixVol_neg :
    sixVol (0, 0, 0) (1, 0, 0) (2, 0, 0) (3, 0, 0) ≠ 1 := by
  norm_num [sixVol, signedSixVol]

theorem sanity_isAchievableSixVol_pos : IsAchievableSixVol 1 2 := by
  refine ⟨(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num [sixVol, signedSixVol]

theorem sanity_isAchievableSixVol_neg : ¬ IsAchievableSixVol 0 1 := by
  rintro ⟨p₀, p₁, p₂, p₃, h0, h1, h2, h3, hv⟩
  have hzero : ∀ p : LatticePoint, InCube 0 p → p = (0, 0, 0) := by
    rintro ⟨a, b, c⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    rw [ha, hb, hc]
  rw [hzero p₀ h0, hzero p₁ h1, hzero p₂ h2, hzero p₃ h3] at hv
  norm_num [sixVol, signedSixVol] at hv

theorem sanity_volumeThreshold_pos : volumeThreshold 5 = 175 := by
  norm_num [volumeThreshold]

theorem sanity_volumeThreshold_neg : volumeThreshold 5 ≠ 176 := by
  norm_num [volumeThreshold]

theorem sanity_topTenList_pos :
    topTenList 5 = [250, 225, 205, 200, 189, 185, 184, 180, 176, 175] := by
  norm_num [topTenList]

theorem sanity_topTenList_neg :
    topTenList 4 ≠ [128, 112, 100, 96, 91, 88, 87, 84, 82, 80] := by
  norm_num [topTenList]

theorem sanity_topTenValues_pos : (189 : ℤ) ∈ topTenValues 5 := by
  decide

theorem sanity_topTenValues_neg : (82 : ℤ) ∉ topTenValues 4 := by
  decide

end LatticeTetrahedraVolumes.Sanity
