/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Schedule.Bound
public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Root

@[expose] public section

/-!
# Known means give an integer readout with relative loss at most the marked weight
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Schedule

open Qatlib.Foundations.PureStateMath
open Component Word Modes Profile
open Real (pi sqrt)

variable {M L : Type} [Fintype M] [Fintype L]

variable {β w : ℝ}

/-- The normalized frequency loss for matching rotations is at most 2w. -/
theorem loss (β : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1) :
    1 - Real.cos (ω β β w) ≤ 2*w := by
  rw [Equal.cosine_eq β hw hu]
  linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos β) hw]

/-- Each prescribed readout time can be implemented on the integer
clock, with a bound depending only on the reference and the phase. -/
theorem count (hw : 0 < w) (hu : w < 1) (hs : 0 < Real.sin (β/2)) (φ : ℝ) :
    (steps (ω β β w) φ:ℝ) ≤ pi/(2*Real.sin (β/2)*sqrt w)+1/2 := by
  have h := (Equal.frequency hw.le hu.le hs.le).1
  have hp : 0 < 2*Real.sin (β/2)*sqrt w := by positivity
  exact (rounding (hp.trans_le h) φ).2.trans
    (add_le_add (div_le_div_of_nonneg_left Real.pi_pos.le hp h) le_rfl)

/-- Correct discrete form of (4.18)–(4.19), with a multiplicative
success guarantee on the general matched-angle input. -/
theorem known [DecidableEq M] [DecidableEq L] (η a : QState (StateIndex M L))
    (hη : Normalized η) (hw : 0 < mass (good η)) (hu : mass (good η) < 1)
    (hs : 0 < Real.sin (β/2)) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    let x := k η a
    let y := l η a
    let u := z₁ β β w x y
    let v := z₂ β β w x y
    let P := peak R w u v
    let t := steps (ω β β w) (shift u v)
    let p := generalizedSuccess β β η a t
    (1-w)*P ≤ p ∧ p ≤ P ∧
      (t:ℝ) ≤ pi/(2*Real.sin (β/2)*sqrt w) + 1/2 := by
  intro w R x y u v P t p
  have he : p = value R w u v (ω β β w) t := by
    unfold p
    rw [readout]
    exact signal β β η a hη hw hu (Equal.nontrivial hs) t
  obtain ⟨hd,hb⟩ := interior β hw hu (Equal.nontrivial hs)
  obtain ⟨hD,hA,hP⟩ := bounds (show 0 ≤ R from Component.nonneg _) hw.le u v
  change P = _ at hP
  rw [he,value]
  refine ⟨?_, ?_, count hw hu hs _⟩
  · have hh := nearest hd hb.le (average R w u v) (swing w u v) (shift u v) hD
    unfold t
    unfold w
    linarith only [hh,mul_le_mul_of_nonneg_left (loss β hw.le hu.le) hD,
      mul_le_mul_of_nonneg_right hA hw.le,congrArg (fun z => (1-mass (good η))*z) hP]
  · rw [hP]
    exact (real_peak hd _ _ _ hD).1 _

end Qatlib.Papers.RecurGrover00.MainResults.Schedule
