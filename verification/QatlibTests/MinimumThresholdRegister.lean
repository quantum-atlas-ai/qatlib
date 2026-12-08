/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.QMinimum99.InterruptMin.RegisterClock
import Qatlib.Papers.QMinimum99.InterruptMin.QuantumProbes

open Qatlib.Papers.QMinimum99 Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

example : ApplyGate (thresholdGate (fun _ : Fin 3 => (7 : ℕ)))
    (Ket (((0 : Fin 3), false), (2 : Fin 3))) = Ket ((0, false), 2) := by
  simpa using threshold_basis (fun _ : Fin 3 => (7 : ℕ)) 0 2 false

example : QueryCount (LiftCircuitTo (Fin 3)
    (queryPrefix (LiftCircuit (SearchCircuit (Fin 3) 8)) 2)) = 2 :=
  held_prefix_queries (by decide : 0 < 3) 8 2

example : ApplyGate (thresholdGate (fun i : Fin 3 => i.val))
    (Ket (((0 : Fin 3), true), (2 : Fin 3))) = Ket ((0, false), 2) := by
  simpa using threshold_basis (fun i : Fin 3 => i.val) 0 2 true

example : (hiddenTable (2 : Fin 5) 1, hiddenTable (2 : Fin 5) 2) = (2, 0) := by decide
