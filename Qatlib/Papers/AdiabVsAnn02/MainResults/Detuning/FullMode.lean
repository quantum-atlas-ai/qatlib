/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Maximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Embedding the positive reference state and bounding the original diagonal
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open Annealing WeightSector
variable {x y : Bits n → ℝ} {z w : Bits n} {d E₀ μ g : ℝ}
open StrongField (clip basis_dot basis_injective)
variable {V₀ : ℕ → ℝ} {v : Fin (n+1) → ℝ}

/-- Physical common lowest energy in the symmetric matrix. -/
def lowest (q n : ℕ) (s : ℝ) (V₀ : ℕ → ℝ) := mean (clip n V₀) (symH q n s)

/-- An unscaled polynomial control on the full diagonal relative to the lowest energy. -/
def size (q n : ℕ) := ((q:ℝ)+3)*(n:ℝ)^3

/-- A small inverse polynomial used to separate the nonsymmetric modes. -/
def spacing (q n : ℕ) := (4*size q n)⁻¹

/-- The polynomial threshold is positive and bounded by one. -/
theorem spacing_bounds (q : ℕ) (hn : 0 < n) : 0 < spacing q n ∧ spacing q n ≤ 1 := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ size q n := one_le_mul_of_one_le_of_one_le
    (by linarith only [Nat.cast_nonneg (α := ℝ) q]) (one_le_pow₀ hh)
  unfold spacing
  have hp : 0 < 4*size q n := by linarith only [ht]
  exact ⟨inv_pos.mpr hp,inv_le_one_of_one_le₀ (by linarith only [ht])⟩

/-- Lifting a sector vector preserves the complete quadratic form. -/
theorem basis_mean (v : Fin (n+1) → ℝ) (q : ℕ) (s : ℝ) :
    mean (basis n *ᵥ v) (matrix q n s) = mean v (symH q n s) := by
  change (basis n *ᵥ v) ⬝ᵥ (matrix q n s *ᵥ (basis n *ᵥ v)) = _
  rw [matrix]
  rw [mulVec_mulVec,WeightSector.cubic,← mulVec_mulVec,basis_dot]
  rfl

/-- The positive symmetric state remains strictly positive on every bit string. -/
theorem lifted_positive (h : Mode q n s V₀) (z : Bits n) : 0 < (basis n *ᵥ clip n V₀) z := by
  rw [expand]
  have hh := Nat.choose_pos (weight_le z)
  exact mul_pos (by positivity) (h.pos (weight_le z))

/-- The positive reference satisfies the full unscaled eigen-equation. -/
theorem reference_rows (h : Mode q n s V₀) :
    CubeRow q n s (lowest q n s V₀) (basis n *ᵥ clip n V₀) := by
  apply cube_rows
  rw [matrix,mulVec_mulVec,WeightSector.cubic,← mulVec_mulVec,h.eigen,mulVec_smul]
  rfl

/-- Bound each shifted diagonal, including at both ends of the interpolation. -/
theorem diagonal_cap (h : Mode q n s V₀) (z : Bits n) :
    Tunneling.onsite q n (hammingWeight z) s-lowest q n s V₀ ≤ size q n := by
  have hn := h.1
  have ht : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hf : field n s*n ≤ (n:ℝ)^3 := by
    have hh : (Nat.choose (n-1) 2:ℝ) ≤ (n:ℝ)^2 := by
      rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      nlinarith
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ h.time.1)).trans hh)
      (Nat.cast_nonneg _)
  have hu := (cubic_upper q (weight_le z)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (weight_le z)) (by positivity))
  have hh := (mul_le_mul_of_nonneg_left hu h.time.1).trans
    (mul_le_of_le_one_left (by positivity) h.time.2.le)
  have he := energy_lower h.1 h.2.1 h.time h.ground
  unfold lowest size Tunneling.onsite
  unfold field at *
  linarith only [he,hf,hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
