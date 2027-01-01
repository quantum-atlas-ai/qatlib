/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Written.Closed

@[expose] public section

/-!
# Perturbation bounds for the exact modal envelope
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Repair

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- The squared modulus is locally Lipschitz with the sum of input norms. -/
theorem square_distance (v z : ℂ) :
    |‖v‖^2-‖z‖^2| ≤ (‖v‖+‖z‖)*‖v-z‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v‖+‖z‖)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le v z) (by positivity)

/-- The complex square has the same Lipschitz estimate. -/
theorem complex_distance (v z : ℂ) :
    ‖v^2-z^2‖ ≤ (‖v‖+‖z‖)*‖v-z‖ := by
  rw [sq_sub_sq,norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)

/-- Stability of the exact peak when replacing just the transfer coordinate. -/
theorem stable (x v z : ℂ) :
    |score x v - score x z| ≤ (‖v‖+‖z‖)*‖v-z‖ := by
  have hm := abs_norm_sub_norm_le (x^2-v^2) (x^2-z^2)
  rw [sub_sub_sub_cancel_left,norm_sub_rev (z^2) (v^2)] at hm
  have ht := abs_le.mp (hm.trans (complex_distance v z))
  have hs := abs_le.mp (square_distance v z)
  rw [score_eq,score_eq,abs_le]
  constructor <;> linarith

/-- The scaled initial marked and unmarked amplitudes have modulus at most one. -/
theorem scaled_means {M L : Type} [Fintype M] [Fintype L]
    (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a) :
    let w := mass (good η)
    ‖scale w (k η a)‖ ≤ 1 ∧ ‖scale (1-w) (l η a)‖ ≤ 1 := by
  intro w
  rw [scale_norm,scale_norm,show 1-w = mass (bad η) by unfold w;linarith [total η hη]]
  exact ⟨mean_bound _ _ (by linarith [total a ha,Component.nonneg (bad a)]),
    mean_bound _ _ (by linarith [total a ha,Component.nonneg (good a)])⟩

/-- The transfer norm is bounded by the normalized physical envelope. -/
theorem transfer_bound {M L : Type} [Fintype M] [Fintype L]
    (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hs : 0 < sin (β/2)) :
    ‖transfer β (mass (good η)) (k η a) (l η a)‖ ≤ 1 := by
  have hh := ceiling β β η a hη ha hw hu (Equal.nontrivial hs)
  dsimp only at hh
  rw [exact_peak hw hu hs] at hh
  apply le_of_sq_le_sq _ zero_le_one
  linarith only [hh,(Equal.lower (scale (mass (good η)) (k η a))
    (transfer β (mass (good η)) (k η a) (l η a))).2,
    Component.nonneg (residual (good η) (good a)),Component.nonneg (residual (bad η) (bad a))]

end Qatlib.Papers.RecurGrover00.MainResults.Repair
