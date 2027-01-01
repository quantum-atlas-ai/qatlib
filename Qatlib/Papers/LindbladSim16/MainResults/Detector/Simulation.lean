/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Detector.Result

@[expose] public section

/-!
# An explicit low-weight ordinary Lindblad simulator for all precisions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Detector

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth grid)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance slots)

variable {D n m q b h k : ℕ}

/-- All work qubits of the independent ordinary circuit including the
two sorting networks, the labels, and each segment's dilution bit. -/
def workspace (m q b h k : ℕ) := k*(Meters.bits m q b h (price m q b h)+1)

/-- A finite gate budget with two sorting networks and only
small-alphabet, count, and single-bit dense synthesis costs. -/
def gates (n m q b h k : ℕ) := Meters.cost n m q b h (price m q b h) k

/-- For a supplied decomposition into products of one-qubit factors
the actual gate word starts with clean workspace, uses no oracle and
has the declared full-diamond channel error. No preparation or Boolean
network hypothesis is needed. -/
theorem simulate (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : Native.ProductLists d L)
    {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    let k := segments L.scale t
    let a := allowance k ε
    let b := depth a
    let h := slots a
    let w := workspace m q b h k
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤ gates n m q b h k ∧
      Circuit.discard (Native.output d w gs) = Rejection.simulation L t ε ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro k a b h w
  exact Meters.ordinary L d hp ht he (computes m q b h)

end Qatlib.Papers.LindbladSim16.MainResults.Detector
