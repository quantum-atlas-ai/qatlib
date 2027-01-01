/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FinalPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single pulse for any distribution with a constant count per row

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Error of the physical final pulse, including detuning. -/
def lastError (m k : ℕ) (γ : ℝ) :=
  2 * lastTime m k * (2*|γ| + 2*|(m:ℝ)*γ-1|)

/-- A scalar times a difference of two unit-ball states. -/
theorem scaled_difference (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (a : ℝ) :
    ‖(a:ℂ) • (x-y)‖ ≤ 2*|a| := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le x y).trans (by linarith)) (abs_nonneg _)

/-- A normalized superposition of active cliques transfers coherently
to the full marked superposition, independent of the bridge positions. -/
theorem Layout.final_pulse (h : Layout R F k) (hm : 0 < m) (hk : 0 < k)
    (hp : 0 < R.card) (γ : ℝ) :
    ‖walk (generator F γ) (lastTime m k) (uniform (rows R)) -
      turn m γ (lastTime m k) • uniform F‖ ≤ lastError m k γ := by
  have ht : 0 ≤ lastTime m k := by unfold lastTime ρ; positivity
  obtain ⟨hr,hb⟩ := row_norms hm hp
  obtain ⟨hf,hf'⟩ := h.mark_norms hk hp
  apply transfer ht (last_clock hm hk)
  · rw [h.last_rows hk]
    exact (scaled_difference hr.le hb.le _).trans (le_add_of_nonneg_right (by positivity))
  · rw [h.last_marks hm]
    refine (norm_add_le _ _).trans (add_le_add (scaled_difference hf.le hf'.le _) ?_)
    refine scaled_difference hf.le ?_ _
    rw [norm_smul,hr,mul_one,Complex.norm_real,Real.norm_eq_abs,lastCoupling,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rho_pos hm).le)]
    exact lastCoupling_le hm (h.le hp)

/-- The M+1 and 2(M+1) searches with the same number of marks in
every clique need no first pulse. -/
theorem one_pulse (h : Layout Finset.univ F k) (hm : 0 < m) (hk : 0 < k) (γ : ℝ) :
    |chance F (walk (generator F γ) (lastTime m k) (start m)) - 1| ≤ 2*lastError m k γ := by
  have hp : 0 < (Finset.univ : Finset (Label m)).card := by simp [Label]
  have he := h.final_pulse hm hk hp γ
  rw [all_rows] at he
  exact measured (turn_norm _ _ _) ((walk_norm (generator_hermitian F γ) _ _).trans
    (start_norm hm)) (h.mark_norms hk hp).1 (certain (by rw [h.count]; positivity)) he

/-- Exact simplification at the common tabulated final rate. -/
theorem last_exact (hm : 0 < m) (k : ℕ) :
    lastError m k (1/m) = 2*Real.pi*ρ k*ρ m := by
  rw [lastError,mul_one_div_cancel (by positivity : (m:ℝ) ≠ 0),sub_self,abs_zero,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/m),← rho_sq,lastTime]
  linear_combination 2*Real.pi*ρ k*ρ m * sqrt_rho hm

end Qatlib.Papers.WongMultimark16.Search.Physical
