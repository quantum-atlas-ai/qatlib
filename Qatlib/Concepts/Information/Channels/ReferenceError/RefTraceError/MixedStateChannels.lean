/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Qatlib.Concepts.Information.Instruments.AdaptiveCP.BranchTrace.QuantumChannel

@[expose] public section

/-!
# Mixed states and quantum channels

This module brings together mixed-state operators and bundled quantum channels as a common
import for reference-error developments. The imported `IsDensityOperator` predicate describes
positive semidefinite unit-trace matrices, while `QuantumChannel` packages completely positive
trace-preserving maps, following the finite-dimensional framework of [Watrous2018].

## Main definitions

* `IsDensityOperator`: the imported density operator predicate.
* `QuantumChannel`: the imported bundled channel type.

## References

* [Watrous, 2018][Watrous2018]
-/

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AdaptiveCP.BranchTrace
