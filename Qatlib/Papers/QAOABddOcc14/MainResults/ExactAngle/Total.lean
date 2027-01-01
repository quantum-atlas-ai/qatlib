/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Algorithm

@[expose] public section

/-!
# The exact search including the empty instance

There is no nonzero critical polynomial when all coefficients vanish.
A distinguished zero phase handles that case separately.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open GridBound (width)
open Selection (value)

/-- The answer for an empty input is a separate symbol. -/
abbrev Answer (D : ℕ) := Option (Code (order D))

/-- Select the zero phase on empty input. Otherwise execute the same
fixed finite integer procedure used for every nonempty instance. -/
def choose (D : ℕ) (t : Finset Test) (U : Hermite.Coefficients (cap t))
    (K : ℕ) (read : (↥t → Ordering) → Code (order D))
    {n : ℕ} (A : E3Instance n) : Answer D :=
  if A.numEquations = 0 then none else some (run D t U K read A)

/-- Exact semantics of the printed finite symbol. -/
def denotes {n D : ℕ} (A : E3Instance n) (a : Answer D) (γ : ℝ) : Prop :=
  match a with
  | none => γ = 0
  | some z => represents D A z γ

/-- If there are no equations, all phases have the same physical mean. -/
theorem empty_score {n : ℕ} {A : E3Instance n} (hm : A.numEquations = 0) (γ : ℝ) :
    qaoaExp A γ (Real.pi / 4) = 0 := by
  have h : presentTriples A = ∅ := Finset.card_eq_zero.mp hm
  have e := Selection.local_value A (-γ)
  simpa only [value, neg_neg, h, Finset.sum_empty, mul_zero] using e

/-- The complete fixed-degree statement uses finite output and returns
an actual maximizer on the original closed interval, including either
endpoint. No uniqueness assumption on the maximum is used. -/
theorem exact_angle (D : ℕ) (hd : 0 < D) :
    ∃ (t : Finset Test) (U : Hermite.Coefficients (cap t)) (K : ℕ)
      (read : (↥t → Ordering) → Code (order D)),
      ∀ {n : ℕ} (A : E3Instance n), A.BoundedOccurrence D →
        let z := choose D t U K read A
        ∃ γ, denotes A z γ ∧ (∀ η, denotes A z η → η = γ) ∧
          |γ| ≤ width D ∧ ∀ φ : ℝ, |φ| ≤ width D →
            qaoaExp A φ (Real.pi/4) ≤ qaoaExp A γ (Real.pi/4) := by
  obtain ⟨t,U,K,read,h⟩ := exact_program D hd
  refine ⟨t,U,K,read,?_⟩
  intro n A hb
  by_cases hm : A.numEquations = 0
  · rw [choose, ite_eq_left hm]
    refine ⟨0,rfl,fun _ hu => hu,by simpa using (width_bounds hd).1,fun φ _ => ?_⟩
    rw [empty_score hm,empty_score hm]
  rw [choose, ite_eq_right hm]
  exact h A hb (Nat.pos_of_ne_zero hm)

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
