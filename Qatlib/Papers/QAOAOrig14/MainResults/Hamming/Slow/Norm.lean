/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Model
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.CostBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator norm on the full interpolation

The initial Hamiltonian has a quadratic incidence coefficient and
a mixer of norm at most n. The terminal operator is diagonal with
cubic entries. These estimates control the entire path uniformly.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Adiabatic Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {n : ℕ}

private theorem coefficient_bound (n : ℕ) : coefficient n ≤ (n:ℝ)^2/2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast ((Nat.choose_le_pow (n-1) 2).trans
    (Nat.pow_le_pow_left (Nat.sub_le n 1) 2))

/-- Cubic bound on the actual initial Hamiltonian. -/
theorem start_bound (n : ℕ) : ‖start n‖ ≤ (n:ℝ)^3 := by
  have hm : ‖op (mixer (Fin n))‖ ≤ (n:ℝ) := by
    change ‖mixer (Fin n)‖ ≤ (n:ℝ)
    simpa only [Fintype.card_fin] using Sensitivity.mixer_bound (V := Fin n)
  rw [start,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coefficient_nonneg _)]
  have hl : ‖(n:ℂ) • (1 : Register n →L[ℂ] Register n)‖ = (n:ℝ) := by
    rw [norm_smul,norm_one,mul_one,Complex.norm_natCast]
  calc
    _ ≤ ((n:ℝ)^2/2) * ((n:ℝ)+n) := by
      exact mul_le_mul (coefficient_bound _) ((norm_sub_le _ _).trans (add_le_add hl.le hm))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The terminal norm is controlled by the actual diagonal entries. -/
theorem finish_bound (hn : 3 ≤ n) : ‖finish n‖ ≤ 3*(n:ℝ)^3 := by
  change ‖driver (cost (n := n))‖ ≤ _
  rw [driver,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact cost_bound hn x

/-- Uniform bound on the generator before scaling by the physical time. -/
theorem path_bound (hn : 3 ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖path n s‖ ≤ 4*((n:ℝ)+1)^3 := by
  rw [path,line]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,
    abs_of_nonneg (sub_nonneg.mpr hs.2)]
  calc
    _ ≤ 1 * (n:ℝ)^3 + 1 * (3*(n:ℝ)^3) := by
      apply add_le_add
      · exact mul_le_mul (sub_le_self _ hs.1) (start_bound n) (norm_nonneg _) zero_le_one
      · exact mul_le_mul hs.2 (finish_bound hn) (norm_nonneg _) zero_le_one
    _ = 4*(n:ℝ)^3 := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
