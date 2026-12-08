module

public import Qatlib.Papers.IcPovmShad21.MainResults.PauliSnapshots

/-! # Physical Pauli records and inverse-shadow checks -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.IcPovmShadow

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Papers.IcPovmShad21.MainResults

/-- The consumer establishes the source consequence on arbitrary finite Pauli registers. -/
public theorem source_pauli_six_mean : PauliSixMeanSpec := pauli_six_mean

/-- One actual positive-mass measurement record reconstructs an operator with a negative
diagonal entry. -/
public theorem matching_positive_record :
    (pauliRecordDist (PauliProjector 2 true) (axis_projector_is_density 2 true)).prob
      (2, true) = 1 / 3 ∧
    PauliShadow true 2 1 1 = -1 :=
  physical_record_negative_snapshot

/-- Coarsening all negative signs does not produce the identity effect. -/
public theorem merged_negative_outcomes :
    coarsenedPauliEffect (fun _ => true) ≠ 1 :=
  (coarsened_pauli_effect_not_identity (fun _ => true)).2

end QatlibTests.IcPovmShadow
