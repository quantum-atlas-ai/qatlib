/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Correction.Guide
public import Qatlib.Papers.RecurGrover00.MainResults.Correction.Instance

@[expose] public section

/-!
# No nontrivial matched phase can always force exact saturation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Correction

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- At every interior reference weight there is a normalized input for
which no common nontrivial phase attains the target, even as a continuous
envelope. All physical integer probabilities are strictly below one. -/
theorem impossible (hw : 0 < w) (hu : w < 1) :
    let η := Example.reference w
    let a := input w
    Normalized η ∧ Normalized a ∧ mass (good η) = w ∧
      mass (residual (bad η) (bad a)) = 0 ∧
      ∀ β : ℝ, 0 < β → β < 2*pi →
        Pair.envelope β β η a < 1 ∧ ∀ t : ℕ, generalizedSuccess β β η a t < 1 := by
  intro η a
  have hη := Example.normalized_ref hw.le hu.le
  have ha := normalized hw hu
  have he : mass (good η) = w := Example.weight hw.le
  have h₁ : 0 < mass (good η) := he.symm ▸ hw
  have h₂ : mass (good η) < 1 := he.symm ▸ hu
  have hz : mass (residual (bad η) (bad a)) = 0 := by
    have h₀ : mean (bad η) (bad a) = (scaleFactor w:ℂ) :=
      Attainment.one_mean (sub_pos.mpr hu) _
    have hr (i : Unit) : residual (bad η) (bad a) i = 0 := by
      rw [Component.residual,h₀]
      exact sub_self _
    simp [mass,hr]
  refine ⟨hη,ha,he,hz,?_⟩
  intro β hb hb'
  obtain ⟨hd,hv⟩ := singular hw hu
  have hn : Pair.envelope β β η a ≠ 1 := by
    intro h
    have hh := (solutions η a hη ha h₁ h₂ hb hb').mp (by rw [hz,sub_zero,h])
    rw [ite_eq_left hd] at hh
    exact hv.ne hh
  obtain ⟨A,D,φ,h,hp⟩ := Pair.canonical β β η a hη ha
  have hu' : Pair.envelope β β η a < 1 := lt_of_le_of_ne (hp.trans_le h.2.2.1) hn
  exact ⟨hu',fun t => (Pair.interval h t).2.trans_lt (hp.symm.trans_lt hu')⟩

end Qatlib.Papers.RecurGrover00.MainResults.Correction
