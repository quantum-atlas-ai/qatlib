/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexSize
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both resonant residuals and the first-stage error budget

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

/-- The input mode exchanges with a complete marked clique up to
2/M in the centered equation. -/
theorem source_leading (hm : 0 < m) (u : Vertex m) (hl : 0 ≤ c) (hh : c ≤ 1) :
    ‖centered u ((m:ℝ)/2+c) (source u) - (ρ m:ℂ) • club u.1‖ ≤
      (ρ m)^2 * 2 := by
  rw [source_action hm,add_sub_cancel_left,norm_smul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (rho_pos hm)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,ket_norm,ket_norm,mul_one]
  have he : |2*c-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  linarith

/-- First trial residual on the original simplex. -/
theorem source_residual (hm : 0 < m) (u : Vertex m) (hl : 0 ≤ c) (hh : c ≤ 1) :
    ‖centered u ((m:ℝ)/2+c) (source u) - (ρ m:ℂ) • destination u c‖ ≤
      11*(ρ m)^2 := by
  have hp := rho_pos hm
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((ρ m:ℂ) • club u.1) _).trans ?_
  rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have he := destination_distance hm u hl hh
  rw [norm_sub_rev] at he
  nlinarith [source_leading hm u hl hh,mul_le_mul_of_nonneg_left he hp.le]

/-- Second trial residual, including the cubic correction to the marked
amplitude. -/
theorem destination_residual (hm : 0 < m) (u : Vertex m) (hl : 0 ≤ c) (hh : c ≤ 1) :
    ‖centered u ((m:ℝ)/2+c) (destination u c) - (ρ m:ℂ) • source u‖ ≤
      11*(ρ m)^2 := by
  have hp := rho_pos hm
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((ρ m:ℂ) • flat m) _).trans ?_
  rw [destination_action hm,add_sub_right_comm,add_sub_cancel_left,
    ← smul_sub,norm_smul,norm_sub_rev (flat m),source_distance hm]
  obtain ⟨ha,hb⟩ := errors hm u hl hh
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  simp only [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have h₂ := mul_le_mul_of_nonneg_left ha (sq_nonneg (ρ m))
  have h₃ := mul_le_mul_of_nonneg_left hb (pow_nonneg hp.le 3)
  linarith [mul_le_mul_of_nonneg_right (rho_le hm) (sq_nonneg (ρ m))]

/-- O(M⁻²) residual in the original energy units. -/
theorem first_budget (hm : 0 < m) (h : allowed m γ c) :
    γ*(11*(ρ m)^2) + |2*(ρ m)^3-γ*ρ m| * 6 ≤ 46*(ρ m)^4 := by
  linarith [mul_le_mul_of_nonneg_right (rate_le hm h).2 (sq_nonneg (ρ m)),mismatch hm h]

/-- The small residual accumulates to at most 23π/√M at the actual
stopping time. -/
theorem first_trial (hm : 0 < m) (u : Vertex m) (h : allowed m γ c) :
    ‖walk (search u γ) (simplexTime1 m) (source u) -
      turn m γ (simplexTime1 m) • destination u c‖ ≤ 23*Real.pi*ρ m := by
  have ht : 0 ≤ simplexTime1 m := by unfold simplexTime1; positivity
  have hd := first_clock hm
  obtain ⟨ha,hb⟩ := trial_bounds hm u h.1 h.2.1
  have he := resonant u (rate_le hm h).1.le h.2.2 ht hd ha hb
    (source_residual hm u h.1 h.2.1) (destination_residual hm u h.1 h.2.1)
  refine (he.trans (mul_le_mul_of_nonneg_left (first_budget hm h) (by positivity))).trans_eq ?_
  linear_combination 46*ρ m * hd

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
