/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.OrderedInsert99.MainResults.ExactInsertion

set_option warningAsError true

open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery

example : ∃ p : ℕ → Fin 2 → ℂ,
    IsUnitaryCircuit (tiPolynomialPreparedWord 2 2 p) ∧
    QueryCount (tiPolynomialPreparedWord 2 2 p) = 2 ∧
    GateCount (tiPolynomialPreparedWord 2 2 p) = 3 ∧
    ∀ j : Fin 4,
      MeasureProb (Run (PhaseOracle (ospBit 2 j)) (tiPolynomialPreparedWord 2 2 p) (Ket 0))
        (tiFoldedEvent 2 (ospFun 2 j)) = 1 :=
  laurent_exact_insertion 2 2 two_position_certificate

example :
    refineInsertion 2 (fun oracle => (if oracle 0 then 1 else 0, 1))
      (fun i => decide (i < 5)) 3 0 = (5, 3) := by decide
