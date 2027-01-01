/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexStates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of the auxiliary uniform vector

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- The approximate input is on the same ray as the exact uniform state. -/
theorem flat_scale (hm : 0 < m) : flat m = (‖flat m‖:ℂ) • start m := by
  have hN : 0 < m*(m+1) := by positivity
  have ht : ‖flat m‖^2 = ((m*(m+1):ℕ):ℝ) * ((ρ m)^2)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [flat_at,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hm),
      Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
  have hx : (‖flat m‖ * ρ (m*(m+1)))^2 = ((ρ m)^2)^2 := by
    rw [mul_pow,ht]
    linear_combination ((ρ m)^2)^2 * rho_square hN
  have he : (ρ m)^2 = ‖flat m‖ * ρ (m*(m+1)) := by
    nlinarith only [hx,sq_nonneg (ρ m),mul_nonneg (norm_nonneg (flat m)) (rho_pos hN).le]
  ext1 v
  rw [flat_at,PiLp.smul_apply,start_at,smul_eq_mul]
  rw [← Complex.ofReal_pow,he,Complex.ofReal_mul]

/-- Replacing 1/√N by 1/M on every vertex costs at most 1/M
in state norm, uniformly over the target vertex. -/
theorem flat_error (hm : 0 < m) : ‖start m-flat m‖ ≤ (ρ m)^2 := by
  have he : 1 ≤ ‖flat m‖ := by nlinarith [flat_norm hm,norm_nonneg (flat m)]
  have hx : start m - flat m = (((1-‖flat m‖:ℝ):ℂ)) • start m := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,← flat_scale hm]
  rw [hx,norm_smul,Complex.norm_real,Real.norm_eq_abs,start_norm hm,mul_one,
    abs_of_nonpos (sub_nonpos.mpr he)]
  nlinarith [flat_norm hm]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
