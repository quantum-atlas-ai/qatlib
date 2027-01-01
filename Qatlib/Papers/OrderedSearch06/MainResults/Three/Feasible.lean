/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Three.First
public import Qatlib.Papers.OrderedSearch06.MainResults.Three.Second
public import Qatlib.Papers.OrderedSearch06.SdpForm.SourceEndpoints
public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.Small

@[expose] public section

/-!
# Exact feasible points for the two- and three-query rows in Table I
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Three

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Papers.OrderedInsert99.MainResults.Circle
open SdpForm

/-- The second vector is invariant under reversal of the nonconstant frequencies. -/
theorem mirror : Qatlib.Papers.OrderedInsert99.MainResults.Circle.Symmetric
    (divide 56 1254400000000 second) := by
  apply Certificate.reflect
  decide +kernel

/-- The first vector differs from the second by the forced skew term. -/
theorem transition : divide 56 1254400000000 first =
    joined (divide 56 1254400000000 second) := by
  apply Certificate.integer_match (by decide) (by decide +kernel)
  decide +kernel

/-- Both actual intermediate polynomials have positive certificates and
satisfy the alternating root constraints at all required points. -/
theorem program : exactTIProgram 56 3 := by
  refine (three_iff _).mpr ⟨_, Certificate.normalized (by decide) (by decide +kernel),
    mirror,second_positive,?_⟩
  rw [← transition]
  exact first_positive

/-- The exact printed SDP, including its specified endpoint matrices,
is feasible for 56 positions and three queries. -/
theorem feasible : PaperSDP 56 3 :=
  (paper_sdp_iff_integer_laurent 56 3).mpr ((integer_laurent_iff_exact 56 3).mpr program)

/-- The two-query six-position example also satisfies the source SDP. -/
theorem six : PaperSDP 6 2 :=
  (paper_sdp_iff_integer_laurent 6 2).mpr
    ((integer_laurent_iff_exact 6 2).mpr Certificate.small_6)

end Qatlib.Papers.OrderedSearch06.MainResults.Three
