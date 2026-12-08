/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.WmFlipTeleport.MainResults.RecordedBranches

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Matrix
open Qatlib.Papers.WmFlipTeleport.MainResults

namespace QatlibTests.WmFlipTeleport

/-- With the complete recorded instrument, accepted mass is 13/25 and the printed ket
using that mass has squared norm 25/13. -/
theorem recorded_mass_and_printed_weight :
    instrumentProb protectedInstrument (outerProduct resource) (false, true) +
        instrumentProb protectedInstrument (outerProduct resource) (true, true) = 13/25 ∧
      bornWeight printedKet = 25/13 ∧ ¬ Normalized printedKet :=
  ⟨recorded_outcome_probabilities, printed_ket_born_weight, printed_ket_not_normalized⟩

/-- Summing retained outputs discards the outcome record without recombining kets. -/
theorem computed_density_sum (ψ : QState (Fin 16)) :
    acceptedOutput (outerProduct ψ) =
      outerProduct (trajectory false false true *ᵥ ψ) +
        outerProduct (trajectory true false true *ᵥ ψ) :=
  accepted_output_eq_trajectory_sum ψ

#print axioms angle_in_protocol_range
#print axioms recorded_complete
#print axioms recorded_mass_and_printed_weight
#print axioms computed_density_sum

end QatlibTests.WmFlipTeleport
