/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Score

@[expose] public section

/-!
# The real sine-cosine form for every measured integer iterate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Equal

open Qatlib.Foundations.PureStateMath
open Component Word Modes
open Real (pi sqrt)

variable {M L : Type} [Fintype M] [Fintype L]

/-- Exact phases after t powers, sharing the same global factor. -/
theorem powers (β w : ℝ) (t : ℕ) :
    phase (plus β β w)^t = (-phase β)^t * phase (ω β β w * t) ∧
    phase (minus β β w)^t = (-phase β)^t * phase (-(ω β β w * t)) := by
  rw [plus,minus,half_turn,half_turn,show (β+β)/2 = β by ring,sub_eq_add_neg,phase_add,phase_add,
    ← neg_mul,← neg_mul,mul_pow,mul_pow, ramp (ω β β w),ramp (-ω β β w),neg_mul]
  exact ⟨rfl,rfl⟩

/-- Exact scaled marked mean after a common-angle search. -/
theorem time (β : ℝ) (η a : QState (StateIndex M L)) (hη : Normalized η)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hs : 0 < Real.sin (β/2)) (t : ℕ) :
    let w := mass (good η)
    let x := k η a
    let y := l η a
    let θ := ω β β w * t
    scale w (k η (orbit β β η a t)) = (-phase β)^t *
      ((Real.cos θ:ℂ) * scale w x + Complex.I * Real.sin θ * transfer β w x y) := by
  intro w x y θ
  have hh := difference hw hu hs x y
  rw [(solution β β η a hη hw hu (nontrivial hs) t).1,
    (powers β w t).1,(powers β w t).2,cartesian θ,cartesian (-θ),Real.cos_neg,Real.sin_neg,
    Complex.ofReal_neg]
  change scale w (z₁ β β w x y * _ - z₂ β β w x y * _) = _
  unfold transfer scale
  linear_combination ((sqrt w:ℂ) * (-phase β)^t * Real.cos θ) * hh

/-- The quarter-turn readout is exact whenever this phase occurs at an integer step. -/
theorem quarter (β : ℝ) (η a : QState (StateIndex M L)) (hη : Normalized η)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hs : 0 < Real.sin (β/2)) (t : ℕ)
    (ht : ω β β (mass (good η)) * t = pi / 2) :
    success β β η a t = mass (residual (good η) (good a)) +
      ‖transfer β (mass (good η)) (k η a) (l η a)‖^2 := by
  have hh := time β η a hη hw hu hs t
  dsimp only at hh
  rw [ht,Real.cos_pi_div_two,Real.sin_pi_div_two,Complex.ofReal_zero,Complex.ofReal_one,
    zero_mul,zero_add,mul_one] at hh
  rw [probability,← Real.sq_sqrt hw.le,← mul_pow]
  change _ + (sqrt (mass (good η)) * ‖k η _‖)^2 = _
  rw [← scale_norm,hh,norm_mul,norm_pow,norm_neg,phase_norm,one_pow,one_mul,
    norm_mul,Complex.norm_I,one_mul,Real.sq_sqrt hw.le]

end Qatlib.Papers.RecurGrover00.MainResults.Equal
