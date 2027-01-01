/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform bound at fixed circuit depth

Each upper vertex increases the boundary constant by at most L.
The lower population therefore costs at most one extra factor of
exp(L B) per upper vertex. The factorial envelope absorbs it.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

variable {n t : ℕ} {A B L V : ℝ} {β γ : Fin p → ℝ} {g : ℝ → ℂ}

theorem mixed_bound (hL : 0 ≤ L) (hK : ∀ x, controlled n L (interaction γ g x))
    (hz : boundedLayer β γ g n t B) (k : ℕ) {m : ℕ} (hm : m ≤ n)
    (hA : 0 ≤ A) (hV : 0 ≤ V) {u v : Bits p → ℂ}
    (hu : controlled n A u) (hv : ∀ x, ‖v x‖ ≤ V) :
    ‖mixed β γ g t k m v u‖ ≤ Real.exp (A*B) * (V * rate β t L B)^k := by
  induction k generalizing u v A with
  | zero =>
    rw [mixed_zero,pow_zero,mul_one]
    exact hz m hm A hA u hu
  | succ k ih =>
    let y := Real.exp ((A+L)*B) * (V * rate β t L B)^k
    rw [mixed_step]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x ∈ shell p t, ‖f β x‖ * V * y := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul,norm_mul]
        have hx : ‖f β x‖ * ‖v x‖ ≤ ‖f β x‖ * V :=
          mul_le_mul_of_nonneg_left (hv x) (norm_nonneg _)
        exact mul_le_mul hx
          (ih (add_nonneg hA hL) (attach_controlled hu (hK x)) (attach_bound hv (hK x).1))
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) hV)
      _ = _ := by
        rw [← Finset.sum_mul,← Finset.sum_mul,← mass]
        simp only [y,add_mul,Real.exp_add,pow_succ,rate]
        ring

/-- A recursion in the number of levels only, independent of n. -/
def budget (β : Fin p → ℝ) (L : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => let B := budget β L t; B + rate β t L B

theorem budget_nonneg (β : Fin p → ℝ) (L : ℝ) (t : ℕ) : 0 ≤ budget β L t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact add_nonneg ih (rate_nonneg β t L _)

theorem uniform (hn : 0 < n) (hL : 0 ≤ L) (hg : g 0 = 1)
    (hK : ∀ x, controlled n L (interaction γ g x)) (β : Fin p → ℝ) (t : ℕ) :
    boundedLayer β γ g n t (budget β L t) := by
  induction t with
  | zero =>
    intro m _ A _ u hu
    rw [budget,mul_zero,Real.exp_zero]
    exact base_bound β γ hg m hu.1
  | succ t ih =>
    intro m hm A hA u hu
    rw [rescaled β γ g t hn m u,budget,mul_add,Real.exp_add]
    apply series_bound hm hn
    intro k
    exact mixed_bound hL hK ih k ((Nat.sub_le _ _).trans hm) hA hA hu hu.2

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
