/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ManyBodyLearn21.GroundLearning.SiteMarginals

/-! An ordinary consumer that retains the second physical qubit. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.ManyBodySiteMarginal

open Qatlib.Papers.ManyBodyLearn21.GroundLearning
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath
open scoped Classical

/-- Keep site one and discard site zero in the displayed two-qubit order. -/
def keepSecond : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
  finSumFinEquiv.trans (Equiv.swap (0 : Fin 2) 1)

/-- Testing the second observed outcome across a tape is exactly testing the
independent law of the second qubit's reduced state. -/
theorem second_site_test (ρ : Operator 4) (hρ : IsDensityOperator ρ) (T : ℕ)
    (test : (Fin T → Fin 1 → Fin 3 × Bool) → Prop) :
    (tensorPauliLaw 2 ρ hρ).probEvent (fun z => test (fun t _ => z t 1)) =
      (tensorPauliLaw 1 (reducedPauliDensity keepSecond ρ)
        (reduced_pauli_density keepSecond ρ hρ)).probEvent test := by
  have h : ∀ i : Fin 1, keepSecond (Sum.inl i) = 1 := by
    intro i
    have h0 : i = 0 := Subsingleton.elim _ _
    subst i
    decide
  simpa only [h] using tensor_born_site_test keepSecond ρ hρ T test

end QatlibTests.ManyBodySiteMarginal
