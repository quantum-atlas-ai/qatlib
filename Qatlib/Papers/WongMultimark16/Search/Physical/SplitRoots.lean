/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.BackgroundStar
public import Qatlib.Papers.WongMultimark16.Search.Physical.FourthOrder
public import Qatlib.Papers.WongMultimark16.Search.Physical.StarModes
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Resolving the fourth-order discrepancy in the retained blocks

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- The off-diagonal in a marked block, with x=1/M. -/
def link (d x : ℝ) := rate d x * Real.sqrt x

/-- A quantitative certificate for the two retained energies at the
printed rate. The parameter a is an arbitrary error in the coefficient. -/
structure Resolved (d x a v : ℝ) : Prop where
  low : v < -1
  equation : cubic d (rate d x) ((link d x)^2) v = 0
  left : backgroundRoot d x ∈ Icc (trial d x (fourthU d-a)) (trial d x (fourthU d+a))
  right : v ∈ Icc (trial d x (fourthV d-a)) (trial d x (fourthV d+a))
  order : backgroundRoot d x < v
  difference : |(v-backgroundRoot d x)/x^4 - 20*d^3| ≤ 2*a

/-- At every sufficiently large size the branches agree through cubic
order, but the background energy is strictly lower. -/
theorem resolved (hd : 0 < d) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∃ v, Resolved d (1/m) a v := by
  let ε := min a (5*d^3)
  have hε : 0 < ε := lt_min ha (by positivity)
  have he : ε ≤ a := min_le_left _ _
  have ht : ε ≤ 5*d^3 := min_le_right _ _
  filter_upwards [background_window hd hε,marked_window d hε,eventually_gt_atTop 0]
    with m hu hv hm
  obtain ⟨v,hv,hw,h⟩ := hv
  have hx : 0 < (1:ℝ)/m := by positivity
  have hs := pow_pos hx 4
  have hb : |(v-backgroundRoot d (1/m))/((1:ℝ)/m)^4 - 20*d^3| ≤ 2*ε := by
    have hu₁ := hu.1
    have hu₂ := hu.2
    have hv₁ := h.1
    have hv₂ := h.2
    simp only [trial,fourthV,fourthU] at hu₁ hu₂ hv₁ hv₂
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hs,div_le_iff₀ hs]
    constructor <;> linarith
  refine ⟨v,hv,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_,hb.trans (by linarith)⟩
  · rw [link,mul_pow,Real.sq_sqrt hx.le]
    exact hw
  · exact (trial_le _ _ (by linarith)).trans hu.1
  · exact hu.2.trans (trial_le _ _ (by linarith))
  · exact (trial_le _ _ (by linarith)).trans h.1
  · exact h.2.trans (trial_le _ _ (by linarith))
  · have hq := (abs_le.mp hb).1
    have hp : 0 < (v-backgroundRoot d (1/m))/((1:ℝ)/m)^4 := by linarith
    exact sub_pos.mp ((div_pos_iff_of_pos_right hs).mp hp)

/-- Couplings to the e,f colors of the unmarked block. -/
def arms3 (x : ℝ) : Fin 2 → ℝ := ![Real.sqrt 2 * link 3 x,link 3 x]

/-- Couplings to e,f of the fourth case. -/
def arms4 (x : ℝ) : Fin 2 → ℝ := ![Real.sqrt 2 * link 4 x,Real.sqrt 2 * link 4 x]

/-- Couplings to e,k,l of the fifth case. -/
def arms5 (x : ℝ) : Fin 3 → ℝ := ![link 3 x,link 3 x,link 3 x]

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
