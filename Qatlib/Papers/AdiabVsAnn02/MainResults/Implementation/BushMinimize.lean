/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushLocalRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Optimization of the second-order expansion without a fitted time

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Complete a square while retaining enough of the quadratic growth
to measure the displacement of the physical optimizer. -/
theorem quadratic_error (hd : 0 ≤ d) (h : |x-y| ≤ C* |z|) :
    d*y+0.003*z^2 ≤ 0.0064*z^2+d*x+100*C^2*d^2 := by
  have ht := sq_nonneg (|z|-200*C*d)
  rw [sub_sq,sq_abs] at ht
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).1 hd,ht,sq_nonneg z]

/-- A physical upper estimate from the *fixed limiting* optimizer. -/
theorem minimum_upper :
    Under (fun n => bushGap n/core n) (fun n => leading+core n*nextGap) := by
  have ht : Under (fun n => bushGapAt n (windowAt n best)/core n)
      (fun n => leading+core n*nextGap) :=
    fixed_expansion.under (Eventually.of_forall fun _ => by linarith)
  refine (under_of_le ?_).trans ht
  filter_upwards [admissible best] with n hn
  apply div_le_div_of_nonneg_right _ (core_pos _).le
  rw [← minimum_eq,← gap_eq]
  exact BushGap.minimum_le _ _ hn

/-- The lower comparison has a fixed quadratic penalty for the offset,
including when the finite optimizer changes branches. -/
theorem Centered.penalty (h : Centered S) :
    Under (fun n => leading+core n*nextGap+0.003*deviationAt S n^2)
      (fun n => bushGapAt n (S n)/core n) := by
  obtain ⟨C,hC,hc⟩ := h.changes
  obtain ⟨D,hD,hd⟩ := h.expansion
  refine ⟨D+100*C^2,by positivity,?_⟩
  filter_upwards [h.band,hc,hd] with n ha hh he
  have hu := quadratic_error (core_pos n).le hh
  have ht : leading+0.0064*deviationAt S n^2 ≤ Hermite.separation (parameter S n) :=
    growth target_value ha
  unfold Oscillator.mesh
  linarith only [hu,ht,(abs_le.mp he).1]

/-- The matching physical lower bound with the displacement retained. -/
theorem minimizing_lower (h : ∀ᶠ n in atTop, optimal n (S n)) :
    Under (fun n => leading+core n*nextGap+0.003*deviationAt S n^2)
      (fun n => bushGap n/core n) := by
  refine (optimal_centered h).penalty.trans (under_of_le ?_)
  filter_upwards [h] with n hn
  exact (congrArg (· / core n) hn.2).le

/-- A second-order estimate in scaled energy units for the actual minimum
over the full closed path. -/
theorem optimized :
    Rate 2 (fun n => bushGap n/core n-(leading+core n*nextGap)) := by
  choose S hS using optimal_exists
  have ht := minimizing_lower (Eventually.of_forall hS)
  refine minimum_upper.pair ((under_of_le ?_).trans ht)
  exact Eventually.of_forall fun _ => le_add_of_nonneg_right (by positivity)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
