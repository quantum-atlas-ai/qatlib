/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AnalogShadows23.TomographicEnsemble

@[expose] public section

namespace QatlibTests.Papers.AnalogTomographicEnsemble

open Qatlib.Papers.AnalogShadows23
open Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout
open Qatlib.Foundations.FiniteStats.BornEstimator
open scoped BigOperators

/-- The eight-outcome device yields a normalized ensemble of compressed rank-at-most-one effects
with weights given by its actual maximally mixed Born probabilities. -/
theorem eight_outcome_ensemble (U : Matrix.unitaryGroup (Fin 2 × Fin 4) ℂ) (m : Fin 2 × Fin 4) :
    (compressedReadout U 0 m).rank ≤ 1 ∧
      (((basisPOVM (Fin 2 × Fin 4)).measure
        (evolvedJointState U 0 (referenceDensity : MState (Fin 2)))) m : ℝ) =
        tomographicWeight U 0 m ∧
      (∑ x, tomographicWeight U 0 x) = 1 :=
  ⟨compressed_readout_rank U 0 m, tomographic_weight_born U 0 m, tomographic_weight_sum U 0⟩

end QatlibTests.Papers.AnalogTomographicEnsemble
