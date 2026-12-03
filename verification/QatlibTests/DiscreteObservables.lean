module

import Qatlib.Concepts.DiscreteCalc.CommutingDiff.DiscreteVectorCalculus
import Qatlib.Concepts.FiniteUpdates.EdgeWrites.EdgeWrites
import Qatlib.Concepts.FiniteUpdates.OverlapBounds.FilteredOverlap
import Qatlib.Concepts.MomentBounds.BridgeMoments.BridgeMomentIdentities
import Qatlib.Concepts.PrefixOpt.RightmostMin.MonotonePrefix

meta import Qatlib.Concepts.FiniteUpdates.EdgeWrites.EdgeWrites

/-! Ordinary consumers of discrete differences and finite update estimates. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts

def incrementSquare : Int :=
  DiscreteCalc.CommutingDiff.diff (fun i : Int => i + 1) (fun i => i * i) 3

example : incrementSquare = 7 := by rfl

def changedEdges : Nat :=
  FiniteUpdates.EdgeWrites.edgeDiff ({1, 2} : Finset Nat) {2, 3}

example : changedEdges = 2 := by decide +kernel

#eval changedEdges

example (cap q : Nat) (state : Nat → Finset Nat)
    (localBound : ∀ i < q, FiniteUpdates.EdgeWrites.edgeDiff (state i) (state (i + 1)) ≤ cap) :
    FiniteUpdates.EdgeWrites.edgeDiff (state 0) (state q) ≤ q * cap :=
  FiniteUpdates.EdgeWrites.edge_write_lower cap q state localBound

#check DiscreteCalc.CommutingDiff.div_curl
#check FiniteUpdates.EdgeWrites.cumulative_write_lower
#check FiniteUpdates.OverlapBounds.filteredBias
#check FiniteUpdates.OverlapBounds.calibration
#check MomentBounds.BridgeMoments.nested_moment_gap
#check PrefixOpt.RightmostMin.rightmost_prefix_antitone
