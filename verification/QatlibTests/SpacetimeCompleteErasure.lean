module

import Qatlib.Papers.SpacetimeLB26.AdaptiveErasure.CompleteErasureChannel
import Mathlib.Algebra.BigOperators.Fin

set_option warningAsError true

open Qatlib.Papers.SpacetimeLB26
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.FiniteLocc.LOCCProgram

open scoped ComplexOrder

private theorem erasedMarkerDensity : IsDensityOperator (1 : Operator 1) := by
  exact ⟨Matrix.PosSemidef.one, by simp⟩

example (ρ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) :
    ChannelAmplification (replacementMap (1 : Operator 1)) 1 ρ (0, 0) (0, 0) =
      ρ (0, 0) (0, 0) + ρ (0, 1) (0, 1) := by
  rw [replacementMap_amplification]
  simp [PartialTrace, Fin.sum_univ_two]

example (R : QuantumChannel 1 2)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (outerProduct (bell (false, false)) *
      ChannelAmplification (R.comp (replacementChannel erasedMarkerDensity)).map 2 ρ).trace.re
      ≤ 1 / 2 :=
  completeErasure_bell_le_half erasedMarkerDensity R ρ hρ htrace
