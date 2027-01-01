/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Blocks.Legal
public import Qatlib.Papers.OrderedSearch06.SdpForm.PrescribedSdpReadout
public import Qatlib.Papers.OrderedInsert99.MainResults.Insertion.AllLengths

@[expose] public section

/-!
# The exact measured comparison procedure supplied by the source SDP
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Recursion

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {b n k : ℕ} [NeZero b]

/-- Transport of the source's real symmetric SDP with E/b and I/b endpoints. -/
theorem characterization : PaperSDP b k ↔ exactTIProgram b k :=
  (paper_sdp_iff_integer_laurent b k).trans (integer_laurent_iff_exact b k)

/-- Fix a single circuit for all threshold inputs. Preparation is charged
as an explicit register unitary as well as the k interleaving gates. -/
def machine (h : PaperSDP b k) : QueryAlgorithm (Fin (2*b)) :=
  (Insertion.actual (characterization.mp h)).choose

/-- The chosen machine realizes the comparison query and the folded event. -/
theorem specification (h : PaperSDP b k) :
    QueryCount (machine h).circuit = k ∧ GateCount (machine h).circuit = k+1 ∧
      SolvesWithError
        (fun t : Fin b => comparisonPhase (NeZero.pos b) (fun i => decide (i < t)))
        (gapOutcomes (NeZero.pos b)) (machine h).circuit (machine h).start 0 :=
  (Insertion.actual (characterization.mp h)).choose_spec

/-- Consume the exact measured gap in the next adaptive stage. -/
def procedure (h : PaperSDP b k) : ExactThresholdRoutine b :=
  QueryAlgorithm.toThresholdRoutine (NeZero.pos b) (machine h) (specification h).2.2

/-- Every invocation pays precisely the number of queries in the base word. -/
theorem queries (h : PaperSDP b k) : (procedure h).queries = k :=
  (specification h).1

end Qatlib.Papers.OrderedSearch06.MainResults.Recursion
