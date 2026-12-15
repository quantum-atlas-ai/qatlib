/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.OrderedSearchInstance
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section
open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
namespace Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

noncomputable def ospControlledPhaseOracle (f : I → Bool) :
    Matrix ((Bool × I) × W) ((Bool × I) × W) ℂ :=
  Matrix.diagonal fun p => if p.1.1 && f p.1.2 then (-1 : ℂ) else 1

noncomputable def ospPlainBusOracle (f : I → Bool) :
    Matrix (I × ((Bool × I) × W)) (I × ((Bool × I) × W)) ℂ :=
  TensorGate (PhaseOracle f) 1

def ospAccessSwap (p : I × ((Bool × I) × W)) : I × ((Bool × I) × W) :=
  if p.2.1.1 then (p.2.1.2, ((true, p.1), p.2.2)) else p

noncomputable def ospRemoveControlledStep :
    Step ((Bool × I) × W) → Circuit (I × ((Bool × I) × W))
  | .gate U => [.gate (TensorGate 1 U)]
  | .query => [.gate (permMatrix ospAccessSwap), .query, .gate (permMatrix ospAccessSwap)]

noncomputable def ospRemoveControlledCircuit (C : Circuit ((Bool × I) × W)) :
    Circuit (I × ((Bool × I) × W)) :=
  C.flatMap ospRemoveControlledStep

end Qatlib.Concepts.OrderedOracle.TiSdpBridge
