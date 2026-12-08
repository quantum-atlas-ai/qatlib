/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ElbenTopo19.MainResults.ConjugateTwirl
import Mathlib.Tactic.NormNum

/-!
# A qubit matrix-element check for the conjugated setting twirl

The output operator in Eq. (A4) has a nonzero matrix element between
the two equal-symbol strings. The untransposed swap has zero there.
-/

@[expose] public section

namespace QatlibTests.ElbenTopoTwirl

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Papers.ElbenTopo19.MainResults
open scoped Matrix

set_option autoImplicit false
set_option warningAsError true

/-- The conjugated arm recovers the off-diagonal equal-symbol element of the
partially transposed swap. The untransposed swap gives zero at that element. -/
theorem conjugate_qubit_corner {S : Type} [Fintype S] (μ : FinDist S)
    (U : S → Operator 2) (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (mom : ∀ b : Fin 2, HasProjectiveMoment μ (fun s => ensembleProjector U (s, b))) :
    conjugatePairTwirl μ U (0, 0) (1, 1) = 1 ∧
      (permMatrix Prod.swap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (0, 0) (1, 1) = 0 := by
  rw [conjugate_pair_twirl_eq_partial_transpose (by decide) μ U hU mom]
  norm_num [PartialTranspose, permMatrix]

end QatlibTests.ElbenTopoTwirl
