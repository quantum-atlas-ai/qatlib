/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Attainment.Peak

@[expose] public section

/-!
# An attainable branch already optimal at time zero
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Attainment

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

variable {M L : Type} [Fintype M] [Fintype L] [DecidableEq M] [DecidableEq L]

/-- If the unmarked mean vanishes there is a discrete optimum even before
any queries, for every pair of rotation angles. -/
theorem immediate (β γ : ℝ) (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a) (hl : l η a = 0) :
    generalizedSuccess β γ η a 0 = 1 - mass (residual (bad η) (bad a)) ∧
      ∀ n : ℕ, generalizedSuccess β γ η a n ≤ generalizedSuccess β γ η a 0 := by
  have he : generalizedSuccess β γ η a 0 = 1 - mass (residual (bad η) (bad a)) := by
    have h := total a ha
    rw [Component.split (bad η) (bad a),show mean (bad η) (bad a) = 0 from hl,
      norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
    rw [readout,success,Component.marked]
    change mass (good a) = _
    linarith
  refine ⟨he,?_⟩
  intro n
  rw [he,readout]
  exact Component.upper β γ η a hη ha n

/-- Away from π the other alignment conditions give a strict gap whenever
the unmarked mean is nonzero, at every integer readout. -/
theorem strict (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1)
    (hb : 0 < β) (hb' : β < 2*pi) (hn : β ≠ pi)
    (h : relative β (k η a) (l η a) = 0 ∨ k η a = 0)
    (hl : l η a ≠ 0) (t : ℕ) :
    generalizedSuccess β β η a t < 1 - mass (residual (bad η) (bad a)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (half_pos hb) (by linarith)
  have he := peak_iff η a hη ha hw hu hb hb' (h.imp_right Or.inl)
  dsimp only at he
  have hp := lt_of_le_of_ne (ceiling β β η a hη ha hw hu (Equal.nontrivial hs))
    (mt he.mp (not_or_intro hn hl))
  rw [readout,Profile.signal β β η a hη hw hu (Equal.nontrivial hs) t]
  refine lt_of_le_of_lt ?_ hp
  obtain ⟨hd,_,hh⟩ := Profile.bounds
    (Component.nonneg (residual (good η) (good a))) hw.le
    (z₁ β β (mass (good η)) (k η a) (l η a)) (z₂ β β (mass (good η)) (k η a) (l η a))
  rw [hh,value]
  have h₀ := Real.neg_one_le_cos
    (2*(ω β β (mass (good η))*t + shift (z₁ β β (mass (good η)) (k η a) (l η a))
      (z₂ β β (mass (good η)) (k η a) (l η a))))
  linarith only [mul_le_mul_of_nonneg_left h₀ hd]

end Qatlib.Papers.RecurGrover00.MainResults.Attainment
