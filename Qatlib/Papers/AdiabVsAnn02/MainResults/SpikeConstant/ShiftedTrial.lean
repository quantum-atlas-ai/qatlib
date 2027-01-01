/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Absolute
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A shifted absolute-value trial state with the sharp leading gain

Adding a uniform constant to the full tent preserves the cost of every
nearest-neighbor difference. The squared norm gains twice the first
absolute moment, while the wall contributes at one weight only.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent Finset QuantumSpike Set

/-- Trial function before dressing with the comparison ground state. -/
def filled (m w : ℕ) := tent m w + 1

/-- The squared norm of the shifted trial after dressing. -/
def size (m : ℕ) (p : ℝ) :=
  variance (4*m) p + shift m p ^ 2 + 2 * average (4*m) p (tent m) + 1

/-- Exact expression for the trial norm. -/
theorem filled_norm (m : ℕ) (p : ℝ) :
    average (4*m) p (fun i => filled m i ^ 2) = size m p := by
  unfold size
  rw [← second]
  have he (i : ℕ) : mass (4*m) p i * filled m i ^ 2 =
      mass (4*m) p i * tent m i ^ 2 + 2 * (mass (4*m) p i * tent m i) + mass (4*m) p i := by
    unfold filled
    ring
  simp only [average,he,sum_add_distrib,total,← mul_sum]

/-- The edge form remains equal to the unperturbed variance. -/
theorem filled_form (m : ℕ) (p : ℝ) :
    form (4*m) p (filled m) = variance (4*m) p := by
  simp only [form,variance,filled,add_sub_add_right_eq_sub,step_sq,average,mul_one,total]

/-- The wall and the two square terms omitted from the lower gain
are evaluated at the actual bias, with all field scales explicit. -/
theorem improved_trial {m : ℕ} (hm : 0 < m) {d s : ℝ} (hd : 0 < d)
    (hs : s ∈ Ico (0:ℝ) 1) :
    let p := bias d s
    scale d s * (2 * average (4*m) p (tent m)) - 3*s*m*atom m p ≤
      spikeFieldGap (4*m) d s * size m p := by
  intro p
  have ht := trial_bound (show 0 < 4*m by omega) hd hs (filled m)
  have h₁ : wall (4*m) s m = 3*s*m := by
    rw [wall,show 4*m/4=m by omega,ite_eq_left rfl]
    push_cast
    ring
  have h₂ : filled m m = 1 := by simp [filled,tent]
  rw [filled_norm,filled_form,show 4*m/4=m by omega,h₁,h₂,one_pow,mul_one] at ht
  have hpos := mul_nonneg (scale_pos hd hs).le (sq_nonneg (shift m p))
  unfold size at ht ⊢
  unfold atom p at *
  linarith only [ht,hpos,scale_pos hd hs]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
