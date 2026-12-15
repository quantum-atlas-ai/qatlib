/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.GeneralAdversaryDefs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.AdaptiveQueryPurification
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.KrausCircuitCompile
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.ObservedRelabel
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.ObservedPairedExecution
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.ObservedPurification
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.DensityPurification
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.KrausCircuitMixed
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PhyslibStates
public import Qatlib.Concepts.Execution.Programs.Execution.CircuitCompile.InstrumentCircuitTransport
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.VariableKrausStatistics
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.InstrumentMachinePrefix

@[expose] public section

/-!
# General adversary extension imports

Collects imports for general adversary bounds, adaptive-query purification, and observed and
instrument circuit compilation. The imported `genAdvFilter` infrastructure belongs to the
adversary framework discussed in [HoyerLeeSpalek2007].

This module provides shared namespace and section setup for extensions, including spectral,
semidefinite, and weighted-source settings; it introduces no new declarations.

## Main statements

* The imports expose adversary definitions together with circuit transport, purification, and
  branch-statistics infrastructure.

## References

* [Hoyer, Lee, and Spalek, 2007][HoyerLeeSpalek2007]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section
open Qatlib.Concepts.AdaptiveCP.BranchTrace

namespace Qatlib.Concepts.AdversaryBounds.AdvDuality

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder ENNReal ComplexConjugate
open Qatlib
open Qatlib

section

variable {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
variable {n q : ℕ} [NeZero q]

set_option maxHeartbeats 0 in

end

section PhaseAdaptiveCompilation
variable {n q : ℕ} [NeZero q] {W H : Type}
  [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H]

end PhaseAdaptiveCompilation

section PhaseAdaptiveLowerBounds
variable {n q : ℕ} [NeZero q] {W : Type} [Fintype W]

end PhaseAdaptiveLowerBounds

section PhaseKrausCompilation
variable {n q d s : ℕ} [NeZero q] {W : Type} [Fintype W]

end PhaseKrausCompilation

section InstrumentNativeQueryStopping
variable {d : ℕ}

end InstrumentNativeQueryStopping

section WeightedSourceAdversaryOptimization
variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

end WeightedSourceAdversaryOptimization

section MinimaxGram
variable {X K : Type} [Fintype X] [Fintype K] [DecidableEq K]

variable [DecidableEq X]

end MinimaxGram

section EqualitySdp
open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Concepts.SdpDuality.StrongDuality
open scoped InnerProductSpace
variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

end EqualitySdp

open Qatlib
open Qatlib.Concepts.AdversaryBounds.AdvDuality.NegativeWeightsMakeAdversariesStronger2006
section SpectralEmbedding
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

end SpectralEmbedding

section Compression
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

end Compression

section ComplexCostOptimization
variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

end ComplexCostOptimization

section BinaryMixed
variable {n q d s : ℕ} [NeZero q] {W : Type} [Fintype W]

end BinaryMixed

section UnboundedSource
variable {n q d : ℕ} [NeZero q] {W : Type} [Fintype W]

end UnboundedSource

end Qatlib.Concepts.AdversaryBounds.AdvDuality
