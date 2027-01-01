/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Profile.Bound

@[expose] public section

/-!
# A bounded signal with the exact invariant ceiling and no supplied phase data
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Profile

open Qatlib.Foundations.PureStateMath
open Component Word Modes
open Real (pi sqrt)

variable {M L : Type} [Fintype M] [Fintype L]

/-- Formula (4.1) has a nonnegative contrast and lies below the indicated
ceiling even when neither extremum is sampled at an integer time. -/
theorem ceiling (β γ : ℝ) (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hβ : phase β ≠ 1) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    let u := z₁ β γ w (k η a) (l η a)
    let v := z₂ β γ w (k η a) (l η a)
    peak R w u v ≤ 1 - mass (residual (bad η) (bad a)) := by
  intro w R u v
  rw [deficit β γ η a hη ha hw hu hβ]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg _))

/-- The orbit possesses a physical sinusoidal description with the
source frequency. This includes empty components and the trivial gate. -/
theorem physical [DecidableEq M] [DecidableEq L] (β γ : ℝ)
    (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a) :
    ∃ A D φ : ℝ, 0 ≤ D ∧ D ≤ A ∧ A+D ≤ 1 ∧
      ∀ t : ℕ, generalizedSuccess β γ η a t =
        A - D * Real.cos (2 * (ω β γ (mass (good η)) * t + φ)) := by
  have steady (h : ∀ t, success β γ η a t = mass (good a)) :
      ∀ t : ℕ, generalizedSuccess β γ η a t =
        mass (good a) - 0 * Real.cos (2 * (ω β γ (mass (good η)) * t + 0)) := by
    intro t
    rw [readout,h,zero_mul,sub_zero]
  have hb : mass (good a) + 0 ≤ 1 := by linarith [total a ha,Component.nonneg (bad a)]
  by_cases hβ : phase β = 1
  · exact ⟨_,_,_,le_refl _,Component.nonneg _,hb,steady (no_mixing hβ γ η a)⟩
  rcases (Component.nonneg (good η)).eq_or_lt with h|hw
  · exact ⟨_,_,_,le_refl _,Component.nonneg _,hb,steady (zero_marked β γ η a h.symm)⟩
  rcases (Component.nonneg (bad η)).eq_or_lt with h|hl
  · exact ⟨_,_,_,le_refl _,Component.nonneg _,hb,steady (zero_unmarked β γ η a hη ha h.symm)⟩
  let w := mass (good η)
  let R := mass (residual (good η) (good a))
  let u := z₁ β γ w (k η a) (l η a)
  let v := z₂ β γ w (k η a) (l η a)
  have hu : mass (good η) < 1 := by linarith [total η hη]
  obtain ⟨h₁,h₂,h₃⟩ := bounds (show 0 ≤ R from Component.nonneg _) hw.le u v
  refine ⟨average R w u v, swing w u v, shift u v,h₁,h₂,?_,?_⟩
  · rw [← h₃]
    exact (ceiling β γ η a hη ha hw hu hβ).trans (sub_le_self _ (Component.nonneg _))
  · intro t
    rw [readout]
    exact signal β γ η a hη hw hu hβ t

end Qatlib.Papers.RecurGrover00.MainResults.Profile
