/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.MonitoredShad23.ReplicaPurity

@[expose] public section

namespace QatlibTests.Papers.MonitoredReplicaMoment

open Matrix Qatlib Qatlib.Papers.MonitoredShad23
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Kronecker

/-- For any input density matrix, the normalized-effect shadow output is read
from the actual second moment by tracing out the second replica. -/
theorem density_replica_moment {O : Type*} [Fintype O] {d : ℕ}
    (K : O → Operator d) (complete : ∑ o, (K o)ᴴ * K o = 1) (hd : d ≠ 0)
    (ρ : MState (Fin d)) :
    (prepareRecords K complete (fun o => dualSnapshot (K o)) ρ.M).mat =
      (d : ℝ) • Matrix.traceRight (((1 : Operator d) ⊗ₖ ρ.M.mat) * replicaMoment K) :=
  dual_shadow_eq_partial_trace K complete hd ρ.M

open Qatlib.Concepts.CopyEvolution.Discriminate

/-- The average squared-state trace is read by the actual register swap on the replica moment. -/
theorem dual_ensemble_purity {O : Type*} [Fintype O] {d : ℕ}
    (K : O → Operator d) :
    Matrix.trace (swapRegisterMatrix d * replicaMoment K) =
      ∑ o, recordWeight (K o) • Matrix.trace ((dualSnapshot (K o)).mat * (dualSnapshot (K o)).mat) :=
  replica_moment_average_purity K

end QatlibTests.Papers.MonitoredReplicaMoment
