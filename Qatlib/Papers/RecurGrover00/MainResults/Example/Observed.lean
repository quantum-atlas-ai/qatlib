/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Example.Transfer

@[expose] public section

/-!
# Exact peak reached at a physical integer time
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Example

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)
variable {w : ℝ}

/-- The actual envelope for the chosen state and angles. -/
def maximum (w : ℝ) : ℝ :=
  let x := k (reference w) input
  let y := l (reference w) input
  Profile.peak (mass (residual (good (reference w)) (good input))) w
    (z₁ (pi/2) (pi/2) w x y) (z₂ (pi/2) (pi/2) w x y)

/-- The normalized exact expression reaches the squared transfer. -/
theorem maximum_eq (hw : 0 < w) (hu : w < 1) : maximum w = amplitude w ^ 2 := by
  have hh : 0 ≤ h := by unfold h; positivity
  have hl := larger hw hu
  unfold maximum
  rw [exact_peak hw hu angle, no_residual hw, zero_add, marked_mean hw, transfer_real hw hu]
  exact collinear hl (by linarith)

/-- No rounding error is needed at an integral quarter turn. -/
theorem measured (hw : 0 < w) (hu : w < 1) (n : ℕ)
    (hn : ω (pi/2) (pi/2) w * n = pi/2) :
    success (pi/2) (pi/2) (reference w) input n = maximum w := by
  have hg := normalized_ref hw.le hu.le
  have he := weight hw.le
  have ht := quarter (pi/2) (reference w) input hg (he.symm ▸ hw)
    (he.symm ▸ hu) angle n (by rwa [he])
  rw [he,no_residual hw,zero_add,transfer_real hw hu,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  exact ht.trans (maximum_eq hw hu).symm

/-- A unitary word implementing the integer-time witness on exactly two labels. -/
theorem word (hw : 0 < w) (hu : w < 1) (n : ℕ)
    (hn : ω (pi/2) (pi/2) w * n = pi/2) :
    ∃ A B : Matrix Register Register ℂ, A ∈ Matrix.unitaryGroup _ ℂ ∧
      B ∈ Matrix.unitaryGroup _ ℂ ∧
      ApplyGate A (Ket (.inl ())) = reference w ∧ ApplyGate B (Ket (.inl ())) = input ∧
      let v := program B A (.inl ()) (pi/2) n
      Qatlib.Foundations.QueryWordCore.Circuit.QueryCount v = n ∧
      MeasureProb (Qatlib.Foundations.QueryWordCore.Circuit.Run
        (generalizedPhaseQuery (pi/2)) v (Ket (.inl ()))) (generalizedMarkedEvent Unit Unit) =
        maximum w := by
  obtain ⟨A,B,hA,hB,h₁,h₂,r⟩ := realize _ _ (normalized_ref hw.le hu.le)
    normalized_input (.inl ()) (.inl ())
  obtain ⟨_,hq,_,_,_,hr⟩ := r (pi/2) (pi/2) n
  exact ⟨A,B,hA,hB,h₁,h₂,hq,hr.trans (measured hw hu n hn)⟩

end Qatlib.Papers.RecurGrover00.MainResults.Example
