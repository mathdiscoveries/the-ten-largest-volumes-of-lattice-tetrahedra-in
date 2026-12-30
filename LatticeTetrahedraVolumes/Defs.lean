/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Specification Definitions for `LatticeTetrahedraVolumes` -/

@[expose] public section

namespace LatticeTetrahedraVolumes

/-- An integer lattice point `(x, y, z) ∈ ℤ³`. -/
abbrev LatticePoint : Type := ℤ × ℤ × ℤ

/-- Membership in the discrete `n`-cube `{0, ..., n}³`. -/
def InCube (n : ℕ) (p : LatticePoint) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ (n : ℤ) ∧
  0 ≤ p.2.1 ∧ p.2.1 ≤ (n : ℤ) ∧
  0 ≤ p.2.2 ∧ p.2.2 ≤ (n : ℤ)

/-- The `3 × 3` integer edge-vector matrix with rows `p₁ - p₀`, `p₂ - p₀`, `p₃ - p₀`. -/
def edgeMatrix (p₀ p₁ p₂ p₃ : LatticePoint) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![p₁.1 - p₀.1, p₁.2.1 - p₀.2.1, p₁.2.2 - p₀.2.2],
    ![p₂.1 - p₀.1, p₂.2.1 - p₀.2.1, p₂.2.2 - p₀.2.2],
    ![p₃.1 - p₀.1, p₃.2.1 - p₀.2.1, p₃.2.2 - p₀.2.2]]

/-- The `4 × 4` homogeneous integer coordinate matrix with rows `(1, xᵢ, yᵢ, zᵢ)`. -/
def homogMatrix (p₀ p₁ p₂ p₃ : LatticePoint) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, p₀.1, p₀.2.1, p₀.2.2],
    ![1, p₁.1, p₁.2.1, p₁.2.2],
    ![1, p₂.1, p₂.2.1, p₂.2.2],
    ![1, p₃.1, p₃.2.1, p₃.2.2]]

/-- Signed normalized volume `6 · vol_signed(conv{p₀, p₁, p₂, p₃}) = det(p₁ - p₀, p₂ - p₀, p₃ - p₀)`. -/
def signedSixVol (p₀ p₁ p₂ p₃ : LatticePoint) : ℤ :=
  (p₁.1 - p₀.1) * ((p₂.2.1 - p₀.2.1) * (p₃.2.2 - p₀.2.2) - (p₂.2.2 - p₀.2.2) * (p₃.2.1 - p₀.2.1)) -
  (p₁.2.1 - p₀.2.1) * ((p₂.1 - p₀.1) * (p₃.2.2 - p₀.2.2) - (p₂.2.2 - p₀.2.2) * (p₃.1 - p₀.1)) +
  (p₁.2.2 - p₀.2.2) * ((p₂.1 - p₀.1) * (p₃.2.1 - p₀.2.1) - (p₂.2.1 - p₀.2.1) * (p₃.1 - p₀.1))

/-- Unsigned normalized volume `6 · vol(conv{p₀, p₁, p₂, p₃}) = |det(p₁ - p₀, p₂ - p₀, p₃ - p₀)|`. -/
def sixVol (p₀ p₁ p₂ p₃ : LatticePoint) : ℤ :=
  |signedSixVol p₀ p₁ p₂ p₃|

/-- Achievability of `v` as `sixVol` of four points in `{0, ..., n}³`. The points may coincide or
be coplanar, and then `v = 0`. -/
def IsAchievableSixVol (n : ℕ) (v : ℤ) : Prop :=
  ∃ p₀ p₁ p₂ p₃ : LatticePoint,
    InCube n p₀ ∧ InCube n p₁ ∧ InCube n p₂ ∧ InCube n p₃ ∧
    sixVol p₀ p₁ p₂ p₃ = v

/-- Lower volume threshold `2n³ - 3n²`. -/
def volumeThreshold (n : ℕ) : ℤ :=
  2 * (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2

/-- Ordered list of the ten largest normalized tetrahedron volumes in `{0, ..., n}³` (`n ≥ 5`). -/
def topTenList (n : ℕ) : List ℤ :=
  let m : ℤ := (n : ℤ)
  [ 2 * m ^ 3,
    m ^ 2 * (2 * m - 1),
    m * (m ^ 2 + (m - 1) ^ 2),
    2 * m ^ 2 * (m - 1),
    m ^ 3 + (m - 1) ^ 3,
    m * (2 * m ^ 2 - 3 * m + 2),
    (m - 1) * (2 * m ^ 2 - m + 1),
    m * (m - 1) * (2 * m - 1),
    (m - 1) ^ 2 * (2 * m + 1),
    m ^ 2 * (2 * m - 3) ]

/-- Underlying finite set of the ten polynomial values in `topTenList n`. -/
def topTenValues (n : ℕ) : Finset ℤ :=
  (topTenList n).toFinset

end LatticeTetrahedraVolumes
