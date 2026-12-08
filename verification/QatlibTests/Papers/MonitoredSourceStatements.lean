/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.MonitoredShad23.SourceStatements

@[expose] public section

namespace QatlibTests.Papers.MonitoredSourceStatements
open Qatlib.Papers.MonitoredShad23

/-- Consume the full record ensemble statement through its ordinary import. -/
theorem consumes_record_ensemble : RecordEnsembleLaw := record_ensemble_law

/-- Consume the ordinary finite measure-and-prepare channel statement. -/
theorem consumes_dual_channel : DualChannelLaw := dual_channel_law

/-- Consume the replica channel and purity statement through its ordinary import. -/
theorem consumes_replica_moment : ReplicaMomentLaw := replica_moment_law

end QatlibTests.Papers.MonitoredSourceStatements
