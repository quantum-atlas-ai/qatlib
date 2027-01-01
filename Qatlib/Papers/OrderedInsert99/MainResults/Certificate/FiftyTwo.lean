/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.Combine
public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.First
public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.Second
public import Qatlib.Papers.OrderedInsert99.MainResults.ExactInsertion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A three-query exact insertion circuit for 52 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Certificate

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}


open Circle
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery

theorem second_symmetric : Circle.Symmetric (divide 52 2433600000000 second) := by
  apply reflect
  decide +kernel

theorem stages : divide 52 2433600000000 first = joined (divide 52 2433600000000 second) := by
  apply integer_match (by decide) (by decide +kernel)
  decide +kernel

/-- A complete solution of the three-query Laurent feasibility problem
for 52 positions. All coefficients are rational. -/
theorem three_queries : exactTIProgram 52 3 := by
  refine (three_iff _).mpr ⟨_, normalized (by decide) (by decide +kernel),
    second_symmetric, second_positive, ?_⟩
  rw [← stages]
  exact first_positive

/-- The prepared word has three queries, four unitary gates including
preparation, and probability one of the correct answer for every shift. -/
theorem insertion52 :
    ∃ p : ℕ → Fin 52 → ℂ,
      IsUnitaryCircuit (tiPolynomialPreparedWord 52 3 p) ∧
      QueryCount (tiPolynomialPreparedWord 52 3 p) = 3 ∧
      GateCount (tiPolynomialPreparedWord 52 3 p) = 4 ∧
      ∀ j : Fin (2*52),
        MeasureProb (Run (PhaseOracle (ospBit 52 j)) (tiPolynomialPreparedWord 52 3 p) (Ket 0))
          (tiFoldedEvent 52 (ospFun 52 j)) = 1 :=
  laurent_exact_insertion _ _ three_queries

end Qatlib.Papers.OrderedInsert99.MainResults.Certificate
