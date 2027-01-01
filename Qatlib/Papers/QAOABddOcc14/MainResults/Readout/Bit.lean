/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Triple
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The signed one-bit readout at mixer angle π/4 in (9)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Readout

variable {n : ℕ}

open Real (pi)

/-- Negate the bits belonging to a support. -/
def flip (S : Finset (Fin n)) (x : Basis n) : Basis n := fun i =>
  if i ∈ S then !(x i) else x i

/-- Two applications restore the input, also when the support is empty. -/
theorem flip_flip (S : Finset (Fin n)) (x : Basis n) : flip S (flip S x) = x := by
  funext i
  by_cases h : i ∈ S <;> simp [flip,h]

/-- Signed measurement weight at a single active or inactive site. -/
def tag (P : Prop) [Decidable P] (z : Bool) : ℂ :=
  if P then (if z then -1 else 1) else 1

/-- The one-bit contraction of the two mixer columns. Active bits
force a flip and contribute the phase of the Pauli Y matrix. -/
theorem bit (P : Prop) [Decidable P] (x y : Bool) :
    (∑ z : Bool, tag P z * ((starRingEnd ℂ) (bitMixer (pi/4) z x) *
      bitMixer (pi/4) z y)) =
    (if P then -Complex.I * tag P x else 1) *
      (if (if P then !x else x) = y then 1 else 0) := by
  by_cases h : P
  · have ht : Real.cos (pi/4) = Real.sin (pi/4) := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    generalize pi/4 = θ at ht ⊢
    have hh := Real.cos_sq_add_sin_sq θ
    rw [ht] at hh
    cases x <;> cases y <;> apply Complex.ext <;>
      simp [tag,h,bitMixer,Complex.mul_re,Complex.mul_im,ht,Complex.sin_ofReal_re] <;>
      nlinarith only [hh]
  · simpa [h,tag] using bitOrth (pi/4) x y

end Qatlib.Papers.QAOABddOcc14.MainResults.Readout
