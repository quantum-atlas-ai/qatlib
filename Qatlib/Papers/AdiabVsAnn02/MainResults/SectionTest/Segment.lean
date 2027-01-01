/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# One certified affine interval between two integer tests

These finite Hermite tests concern the coefficient in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m : ℕ} {a b c d x y z h t : ℝ}
variable {f g : ℕ → ℝ} {P Q : Digits} {A B E F D J : ℤ}
variable {v w : List ℤ} {q : Bool}

/-- A common finite trial determines the auxiliary border at either
endpoint. Its specific coefficients are used only by the exact tests. -/
def weights (v : List ℤ) : List ℤ :=
  (List.range v.length).map fun j => (j.factorial:ℤ)*read v j

/-- Lower and upper sheets and the level-zero upper threshold. -/
structure Endpoint where
  /-- Lower comparison polynomial. -/
  down : Digits
  /-- Upper comparison polynomial. -/
  up : Digits
  /-- Upper threshold in units of the common denominator. -/
  base : ℤ

/-- Exact upper and lower conditions at one value, with the required
separation already included in the lower test for level one. -/
def Endpoint.accept (C : Endpoint) (A J : ℤ) (m : ℕ) (v : List ℤ) : Prop :=
  C.down.lower A ∧ C.up.upper A ∧ C.up.test C.base (m+2) (data v) ≤ 0 ∧
    lowerCheck C.down (C.base+J) m true (weights v) = true

instance (C : Endpoint) (A J : ℤ) (m : ℕ) (v : List ℤ) :
    Decidable (C.accept A J m v) := by unfold Endpoint.accept;infer_instance

/-- Both comparisons use common bases at the two endpoints. -/
def Segment (A B J : ℤ) (m : ℕ) (v : List ℤ) (L R : Endpoint) : Prop :=
  L.down.width = R.down.width ∧ L.up.width = R.up.width ∧ Pair false (m+2) v [] ∧
    L.accept A J m v ∧ R.accept B J m v

instance (A B J : ℤ) (m : ℕ) (v : List ℤ) (L R : Endpoint) :
    Decidable (Segment A B J m v L R) := by unfold Segment;infer_instance

/-- A lower bound on every separation across a closed real interval.
The integer parameters use the same denominator as the comparisons. -/
def Bound (A B J : ℤ) : Prop :=
  ∀ x ∈ Set.Icc (real A) (real B), real J ≤ separation x

/-- The common upper vector and lower hyperplane permit affine
interpolation without a gap between consecutive tested points. -/
theorem Segment.bound {L R : Endpoint} (h : Segment A B J m v L R) : Bound A B J := by
  obtain ⟨hd,hu,hp,⟨hl₀,hl₁,hv,hw⟩,hr₀,hr₁,hy,hz⟩ := h
  intro x hx
  apply secant_gap (A₀ := real L.base) (A₁ := real R.base)
    (B₀ := real (L.base+J)) (B₁ := real (R.base+J)) _ _ _ _ hx
  · rw [real_add,add_comm]
  · rw [real_add,add_comm]
  · intro r hr
    exact interval_upper hr (by rw [Digits.sheet,Digits.sheet];simp [model,hu])
      (Digits.valid hl₁.1).width (Digits.above hl₁) (Digits.above hr₁)
      (Digits.trial (spare hv) hp) (Digits.trial (spare hy) hp)
  intro r hr
  exact interval_lower hr (restriction_row m (weights v))
    (by rw [Digits.sheet,Digits.sheet];simp [model,hd])
    (Digits.valid hl₀.1) (Digits.valid hr₀.1) (Digits.below hl₀) (Digits.below hr₀)
    (checked hw) (checked hz)

/-- Join two closed intervals without a separate ordering assumption. -/
theorem Bound.join (h : Bound A B J) (u : Bound B D J) : Bound A D J := by
  intro x hx
  rcases le_total x (real B) with he|he
  · exact h x ⟨hx.1,he⟩
  exact u x ⟨he,hx.2⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
