/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Component.Coordinates

@[expose] public section

/-!
# The two-dimensional system on the actual weighted means
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Modes

open Qatlib.Foundations.PureStateMath
open Component Word
open Real (pi sqrt)

variable {M L : Type} [Fintype M] [Fintype L]

/-- Marked diagonal coefficient of Eq. (3.22). -/
def aa (β γ w : ℝ) : ℂ := (1 - phase β) * phase γ * w - phase γ

/-- Off-diagonal coefficient of Eq. (3.23). -/
def bb (β w : ℝ) : ℂ := (1 - phase β) * (1 - w)

/-- Marked coupling of Eq. (3.24). -/
def cc (β γ w : ℝ) : ℂ := (1 - phase β) * phase γ * w

/-- Unmarked diagonal coefficient of Eq. (3.25). -/
def dd (β w : ℝ) : ℂ := (1 - phase β) * (1 - w) - 1

/-- Initial or propagated marked mean. -/
def k (η a : QState (StateIndex M L)) : ℂ := mean (good η) (good a)

/-- Initial or propagated unmarked mean. -/
def l (η a : QState (StateIndex M L)) : ℂ := mean (bad η) (bad a)

/-- The common term can be recovered solely from the two weighted means. -/
theorem forcing (β γ : ℝ) (η a : QState (StateIndex M L)) (hη : Normalized η) :
    let w := mass (good η)
    drive β γ η a = cc β γ w * k η a + bb β w * l η a := by
  have ho : mass (bad η) = 1 - mass (good η) := by linarith [total η hη]
  dsimp only [drive,k,l,cc,bb]
  rw [← recover, ← recover, ho, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- The actual amplitudes, without supplied modal coefficients, satisfy
the recurrence (3.19). Only the two sector weights need be positive. -/
theorem system (β γ : ℝ) (η a : QState (StateIndex M L)) (hη : Normalized η)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (t : ℕ) :
    let w := mass (good η)
    let v := orbit β γ η a t
    let y := orbit β γ η a (t+1)
    k η y = aa β γ w * k η v + bb β w * l η v ∧
    l η y = cc β γ w * k η v + dd β w * l η v := by
  have hb : 0 < mass (bad η) := by linarith [total η hη]
  obtain ⟨x,y⟩ := Component.next β γ η a t
  dsimp only [k,l]
  rw [x,y,mean_step hw.ne',mean_step hb.ne',forcing β γ η _ hη]
  dsimp only [k,l,aa,bb,cc,dd]
  constructor <;> ring

end Qatlib.Papers.RecurGrover00.MainResults.Modes
