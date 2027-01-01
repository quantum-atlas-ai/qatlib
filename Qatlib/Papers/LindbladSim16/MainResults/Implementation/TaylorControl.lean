/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Effective
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A third-order tail estimate for the exponential in Appendix A

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Reset
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.ReferenceError.RefTraceError
variable {δ : ℝ}


namespace ResetExample

/-- Error after retaining the terms of order zero, one and two. -/
def tail {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :=
  NormedSpace.exp A - (1 + A + (1/2 : ℂ) • A^2)

/-- Pointwise scalar domination for the spectral-norm exponential series. -/
theorem tail_majorant {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) :
    ‖tail A‖ ≤ Real.exp ‖A‖ - (1 + ‖A‖ + ‖A‖^2/2) := by
  have h₁ := (hasSum_nat_add_iff' 3).mpr
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  have h₂ := (hasSum_nat_add_iff' 3).mpr
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖)
  have h := h₁.norm_le_of_bounded h₂ (fun i => by
    rw [norm_smul,norm_inv,Complex.norm_natCast,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity))
  have hg : (2:ℝ)⁻¹ * ‖A‖^2 = ‖A‖^2/2 := by ring
  norm_num [tail,Finset.sum_range_succ,Nat.factorial,Real.exp_eq_exp_ℝ,hg,
    smul_eq_mul,one_div] at h ⊢
  linarith only [h]

/-- Explicit cubic remainder of the scalar exponential. -/
theorem scalar_tail (ht : 0 ≤ δ) (hs : δ ≤ 1) :
    Real.exp δ - (1 + δ + δ^2/2) ≤ δ^3 * (2/9) := by
  have h := Real.exp_bound (by rwa [abs_of_nonneg ht] : |δ| ≤ 1) (by decide : 0 < 3)
  rw [abs_of_nonneg ht] at h
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [(abs_le.mp h).2]

/-- The operator estimate used to control the cubic error on the prescribed input. -/
theorem cubic {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (h : ‖A‖ ≤ 1) :
    ‖tail A‖ ≤ ‖A‖^3 * (2/9) :=
  (tail_majorant A).trans (scalar_tail (norm_nonneg A) h)

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
