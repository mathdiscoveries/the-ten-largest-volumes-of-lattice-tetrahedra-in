/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LatticeTetrahedraVolumes.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordering, Cardinality, and Explicit Witness Constructions

Proves Claims `C1` (`topTenList_strictly_decreasing_and_card`) and `C2` (`topTenValues_achievable`),
plus the explicit `n = 4` witness achieving normalized volume `82`.
-/

@[expose] public section

namespace LatticeTetrahedraVolumes

private lemma pairwise_gt_cons {a b : ℤ} {l : List ℤ}
    (hab : a > b) (hl : (b :: l).Pairwise (· > ·)) :
    (a :: b :: l).Pairwise (· > ·) := by
  rw [List.pairwise_cons]
  refine ⟨?_, hl⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hab
  · exact lt_trans (List.rel_of_pairwise_cons hl hx') hab

/-- For `n ≥ 4`, the ten polynomials in `topTenList n` are strictly decreasing. -/
theorem topTenList_pairwise_gt (n : ℕ) (hn : 4 ≤ n) :
    (topTenList n).Pairwise (· > ·) := by
  have hm : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  set m : ℤ := (n : ℤ)
  unfold topTenList
  dsimp only
  apply pairwise_gt_cons (by nlinarith)
  apply pairwise_gt_cons (by nlinarith)
  apply pairwise_gt_cons (by nlinarith)
  apply pairwise_gt_cons (by nlinarith)
  apply pairwise_gt_cons (by nlinarith)
  apply pairwise_gt_cons (by nlinarith)
  apply pairwise_gt_cons (by nlinarith)
  apply pairwise_gt_cons (by nlinarith)
  apply pairwise_gt_cons (by nlinarith)
  exact List.pairwise_singleton _ _

/-- Claim C1: For all `n ≥ 4`, the ten polynomials are strictly decreasing, form a 10-element
set, and all lie at or above `2n³ - 3n²`. -/
theorem topTenList_strictly_decreasing_and_card (n : ℕ) (hn : 4 ≤ n) :
    (topTenList n).Pairwise (· > ·) ∧
    (topTenValues n).card = 10 ∧
    ∀ v ∈ topTenValues n, volumeThreshold n ≤ v := by
  have hpw := topTenList_pairwise_gt n hn
  have hnodup : (topTenList n).Nodup := hpw.imp (fun h => ne_of_gt h)
  have hcard : (topTenValues n).card = 10 := by
    rw [topTenValues, List.toFinset_card_of_nodup hnodup]
    rfl
  have hm : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hge : ∀ v ∈ topTenValues n, volumeThreshold n ≤ v := by
    intro v hv
    rw [topTenValues, List.mem_toFinset] at hv
    simp only [topTenList, List.mem_cons, List.not_mem_nil, or_false] at hv
    rw [volumeThreshold]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> nlinarith
  exact ⟨hpw, hcard, hge⟩

/-- Displacements from the alternating corners of the side-`n` cube. The resulting vertices lie in
`{0, ..., n}³` when all displacement entries are at most `n`. -/
def canonTet (n : ℕ) (dx dy dz : ℕ × ℕ × ℕ × ℕ) : Fin 4 → LatticePoint
  | 0 => ((dx.1 : ℤ), (dy.1 : ℤ), (dz.1 : ℤ))
  | 1 => ((n : ℤ) - (dx.2.1 : ℤ), (dy.2.1 : ℤ), (n : ℤ) - (dz.2.1 : ℤ))
  | 2 => ((n : ℤ) - (dx.2.2.1 : ℤ), (n : ℤ) - (dy.2.2.1 : ℤ), (dz.2.2.1 : ℤ))
  | 3 => ((dx.2.2.2 : ℤ), (n : ℤ) - (dy.2.2.2 : ℤ), (n : ℤ) - (dz.2.2.2 : ℤ))

private lemma isAchievable_of_canonTet {n : ℕ} {dx dy dz : ℕ × ℕ × ℕ × ℕ} {v : ℤ}
    (hx : dx.1 ≤ n ∧ dx.2.1 ≤ n ∧ dx.2.2.1 ≤ n ∧ dx.2.2.2 ≤ n)
    (hy : dy.1 ≤ n ∧ dy.2.1 ≤ n ∧ dy.2.2.1 ≤ n ∧ dy.2.2.2 ≤ n)
    (hz : dz.1 ≤ n ∧ dz.2.1 ≤ n ∧ dz.2.2.1 ≤ n ∧ dz.2.2.2 ≤ n)
    (hdet : signedSixVol (canonTet n dx dy dz 0) (canonTet n dx dy dz 1)
      (canonTet n dx dy dz 2) (canonTet n dx dy dz 3) = v)
    (hnonneg : 0 ≤ v) :
    IsAchievableSixVol n v := by
  refine ⟨canonTet n dx dy dz 0, canonTet n dx dy dz 1,
    canonTet n dx dy dz 2, canonTet n dx dy dz 3, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [InCube, canonTet]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · dsimp only [InCube, canonTet]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · dsimp only [InCube, canonTet]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · dsimp only [InCube, canonTet]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [sixVol, hdet, abs_of_nonneg hnonneg]

/-- Claim C2: For all `n ≥ 2`, every value in `topTenValues n` is achieved by a lattice
tetrahedron in `{0, ..., n}³`. -/
theorem topTenValues_achievable (n : ℕ) (hn : 2 ≤ n) :
    ∀ v ∈ topTenValues n, IsAchievableSixVol n v := by
  have hm : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hsq : (0 : ℤ) ≤ (n : ℤ) ^ 2 := sq_nonneg _
  have hm1 : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
  intro v hv
  rw [topTenValues, List.mem_toFinset] at hv
  simp only [topTenList, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isAchievable_of_canonTet (dx := (0, 0, 0, 0)) (dy := (0, 0, 0, 0)) (dz := (0, 0, 0, 0))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [canonTet, signedSixVol]; push_cast; ring) (by nlinarith)
  · exact isAchievable_of_canonTet (dx := (0, 0, 0, 0)) (dy := (0, 0, 0, 0)) (dz := (0, 0, 0, 1))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [canonTet, signedSixVol]; push_cast; ring) (by nlinarith)
  · exact isAchievable_of_canonTet (dx := (0, 0, 0, 0)) (dy := (0, 0, 0, 1)) (dz := (0, 1, 0, 0))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [canonTet, signedSixVol]; push_cast; ring) (by nlinarith [sq_nonneg ((n : ℤ) - 1)])
  · exact isAchievable_of_canonTet (dx := (0, 0, 0, 0)) (dy := (0, 0, 0, 0)) (dz := (0, 1, 0, 1))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [canonTet, signedSixVol]; push_cast; ring) (by nlinarith)
  · exact isAchievable_of_canonTet (dx := (0, 0, 1, 0)) (dy := (0, 0, 0, 1)) (dz := (0, 1, 0, 0))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [canonTet, signedSixVol]; push_cast; ring)
      (by nlinarith [sq_nonneg ((n : ℤ) - 1)])
  · exact isAchievable_of_canonTet (dx := (0, 0, 0, 0)) (dy := (0, 0, 0, 1)) (dz := (0, 2, 0, 0))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [canonTet, signedSixVol]; push_cast; ring)
      (mul_nonneg (by omega) (by nlinarith))
  · exact isAchievable_of_canonTet (dx := (0, 0, 1, 0)) (dy := (0, 0, 0, 1)) (dz := (1, 0, 0, 0))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [canonTet, signedSixVol]; push_cast; ring)
      (mul_nonneg hm1 (by nlinarith))
  · exact isAchievable_of_canonTet (dx := (0, 0, 0, 0)) (dy := (0, 0, 0, 1)) (dz := (0, 1, 0, 1))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [canonTet, signedSixVol]; push_cast; ring)
      (mul_nonneg (mul_nonneg (by omega) hm1) (by omega))
  · exact isAchievable_of_canonTet (dx := (0, 1, 0, 0)) (dy := (0, 0, 0, 1)) (dz := (1, 0, 0, 0))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [canonTet, signedSixVol]; push_cast; ring)
      (mul_nonneg (sq_nonneg ((n : ℤ) - 1)) (by omega))
  · exact isAchievable_of_canonTet (dx := (0, 0, 0, 0)) (dy := (0, 0, 0, 0)) (dz := (0, 1, 0, 2))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [canonTet, signedSixVol]; push_cast; ring) (by nlinarith)

/-- Explicit witness showing `82` is achievable as `6 · vol` in `{0, ..., 4}³`. -/
theorem isAchievableSixVol_four_82 : IsAchievableSixVol 4 82 := by
  refine ⟨(0, 0, 1), (4, 0, 4), (4, 3, 0), (2, 4, 4), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num [sixVol, signedSixVol]

end LatticeTetrahedraVolumes
