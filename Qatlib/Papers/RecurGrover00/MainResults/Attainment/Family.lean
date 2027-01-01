/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Attainment.Input

@[expose] public section

/-!
# Aligned full-support instances strictly below the variance ceiling
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Attainment

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- At every interior weight and every nontrivial common angle other
than π, this two-label family satisfies the exact adjustment formula with
two nonzero means. Its real envelope and every measured output are below
the unit leading value. -/
theorem aligned (hw : 0 < w) (hu : w < 1)
    (hb : 0 < β) (hb' : β < 2*pi) (hn : β ≠ pi) :
    let η := Example.reference w
    let a := input β w
    let x := k η a
    let y := l η a
    let R := mass (residual (good η) (good a))
    let P := peak R w (z₁ β β w x y) (z₂ β β w x y)
    Normalized η ∧ Normalized a ∧ mass (good η) = w ∧
      ‖x‖ = 1 ∧ y = 1 ∧ β = pi - 2*(x.arg-y.arg) ∧ relative β x y = 0 ∧
      rhs17 R β w x y = 1 ∧ P < 1 ∧ ∀ t : ℕ, generalizedSuccess β β η a t < 1 := by
  intro η a x y R P
  have hη := Example.normalized_ref hw.le hu.le
  have ha := input_norm β hw.le hu.le
  have he := Example.weight hw.le
  obtain ⟨hx,hy,hh,hr⟩ := input_data hw hu hb hb'
  have hz : mass (residual (bad η) (bad a)) = 0 := by
    have h₀ : mean (bad η) (bad a) = 1 := hy
    have h₁ (i : Unit) : residual (bad η) (bad a) i = 0 := by
      rw [Component.residual,h₀,mul_one]
      exact sub_self _
    simp [mass,h₁]
  have h₁ : 0 < mass (good η) := he.symm ▸ hw
  have h₂ : mass (good η) < 1 := he.symm ▸ hu
  have h₃ : l η a ≠ 0 := hy.trans_ne one_ne_zero
  have ht := Match.leading_ceiling η a hη ha (β := β) (Or.inl hr)
  have hm := peak_iff η a hη ha h₁ h₂ hb hb' (Or.inl hr)
  have hc := ceiling β β η a hη ha h₁ h₂
    (Equal.nontrivial (Real.sin_pos_of_pos_of_lt_pi (half_pos hb) (by linarith)))
  have hs := strict η a hη ha h₁ h₂ hb hb' hn (Or.inl hr) h₃
  have hp := lt_of_le_of_ne hc (mt hm.mp (not_or_intro hn h₃))
  rw [show mass (good η) = w from he,hz,sub_zero] at ht hp
  rw [hz,sub_zero] at hs
  exact ⟨hη,ha,he,hx,hy,hh,hr,ht,hp,hs⟩

end Qatlib.Papers.RecurGrover00.MainResults.Attainment
