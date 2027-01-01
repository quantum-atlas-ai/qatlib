/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexControl
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexGroups
public import Qatlib.Papers.Connectivity14.MainResults.SimplexComplete
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact second switching rate and physical search on the marked clique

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

/-- The second stage starts with the marked clique and transfers to the
marked vertex. Both residuals are bounded independently of M. -/
theorem second_pair (hm : 0 < m) (u : Vertex m) :
    ‖centered u m (club u.1) - (((m:ℝ)*ρ m:ℝ):ℂ) • ket u‖ ≤ 2 ∧
    ‖centered u m (ket u) - (((m:ℝ)*ρ m:ℝ):ℂ) • club u.1‖ ≤ 2 := by
  rw [center_club,center_ket hm,Complex.ofReal_natCast,Complex.ofReal_mul,
    Complex.ofReal_natCast,add_sub_cancel_right]
  constructor
  · exact (norm_add_le _ _).trans_eq (by rw [norm_neg,club_norm hm,column_norm hm]; norm_num)
  · rw [add_sub_right_comm,add_sub_cancel_left,sub_self,zero_sub,neg_smul,one_smul]
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg,ket_norm,ket_norm]; norm_num)

/-- The response at the second critical rate on an arbitrary input. -/
def second (u : Vertex m) := walk (search u (gammaC2 m)) (simplexTime2 m)

/-- Global phase at the second critical rate. -/
def phase₂ (m : ℕ) := turn m (gammaC2 m) (simplexTime2 m)

/-- Exact full-graph transfer at 1/M with state error at most 2π/√M. -/
theorem second_stage (hm : 0 < m) (u : Vertex m) :
    ‖second u (club u.1) - phase₂ m • ket u‖ ≤ 2*Real.pi*ρ m := by
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  have hg : 0 ≤ gammaC2 m := by unfold gammaC2; positivity
  have hb : gammaC2 m * (m:ℝ) = 1 := one_div_mul_cancel hn.ne'
  have ht : 0 ≤ simplexTime2 m := by unfold simplexTime2; positivity
  have hd : ρ m * simplexTime2 m = Real.pi/2 := rho_clock hm
  obtain ⟨hu,hv⟩ := second_pair hm u
  have he := resonant u hg hb ht hd (club_norm hm u.1).le (ket_norm u).le hu hv
  rw [← mul_assoc,hb,one_mul,sub_self,abs_zero,zero_mul,add_zero] at he
  refine he.trans_eq ?_
  rw [show gammaC2 m = (ρ m)^2 from (rho_sq m).symm]
  linear_combination 4*ρ m * hd

/-- The same physical transfer from the exact blue state of the paper. -/
theorem second_blue (hm : 3 ≤ m) (u : Vertex m) :
    ‖second u (blue u) - phase₂ m • ket u‖ ≤ (2+2*Real.pi)*ρ m := by
  have he := blue_error hm u
  rw [norm_sub_rev] at he
  exact (propagate (hermitian u _) _ he (second_stage (by omega) u)).trans_eq (by ring)

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
