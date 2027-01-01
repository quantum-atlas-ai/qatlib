/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Written.Polar

@[expose] public section

/-!
# Identifying the leading coefficient with the original invariant expression
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Written

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- The real-valued expression in the previous library entry agrees with
the leading term here. The variance argument is the unmarked variance itself. -/
theorem original (hw : 0 ≤ w) (hu : w ≤ 1) (β R S : ℝ) (x y : ℂ)
    (he : R + (1-w)*S + energy w x y = 1) :
    rhs17 R β w x y =
      pmaxClosed (1-w) S ‖y‖ ‖x‖ (relative β x y) w := by
  have h : phase (relative β x y) =
      Complex.exp ((relative β x y:ℂ) * Complex.I) := by rw [phase,mul_comm]
  rw [rhs17,score_eq,scale_norm,lead_norm,mul_pow,mul_pow,Real.sq_sqrt hw,
    Real.sq_sqrt (sub_nonneg.mpr hu),angle_term hw hu,h,pmaxClosed]
  unfold energy at he
  simp only [← sq]
  linarith only [he]

/-- Equality with (4.17) before the stated remainder for actual normalized
inputs on full support. This equality does not make the remainder linear. -/
theorem leading_term {M L : Type} [Fintype M] [Fintype L]
    (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (h : ∀ i, bad η i ≠ 0) (hu : mass (good η) < 1) (β : ℝ) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    rhs17 R β w (k η a) (l η a) =
      pmaxClosed (1-w) (variance (bad η) (bad a)) ‖l η a‖ ‖k η a‖
        (relative β (k η a) (l η a)) w := by
  intro w R
  apply original (Component.nonneg _) hu.le
  have hb : 1-w = mass (bad η) := by unfold w;linarith [total η hη]
  rw [hb,variance_prime _ _ h (by rw [← hb];exact (sub_pos.mpr hu).ne')]
  exact total_energy η a hη ha

end Qatlib.Papers.RecurGrover00.MainResults.Written
