/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Readout.Windows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 12 with the two predicate accounting conventions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Readout

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open AePaddingOutputTransport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N M k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

/-- The original word and the padded word differ by a single call on a
clean flag. Both induce the law used in the accuracy proof. -/
theorem resources (hM : 0 < M) (A : Matrix I I ℂ) (j : I) :
    aeForwardAccesses (aeAccessWord (I:=I) M) = M ∧
    aeBackwardAccesses (aeAccessWord (I:=I) M) = M - 1 ∧
    QueryCount (countedAECircuit M A j) = M - 1 ∧
    QueryCount (aePaddedAECircuit M A j) = M ∧
    GateCount (aePaddedAECircuit M A j) = 5*(M-1)+3 := by
  have h := prepared_ae_separate_access_counts (I:=I) M hM
  exact ⟨h.1,h.2.1,(prepared_ae_access_ledger M hM A j).1,padded_query_exact_M M hM A j⟩

theorem born (hM : 0 < M) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (z : Fin M) :
    (law hM hA j S).prob z =
      MeasureProb (Run (aeControlledGate M (preparedMark S))
        (aePaddedAECircuit M A j) (input hM j)) (univ.filter (fun p => p.1 = z)) := by
  rw [pad_same]
  rfl

/-- Success for every positive M, in particular M = 1 on an arbitrary
finite workspace. The strict tail probability is retained. -/
theorem theorem12 (hM : 0 < M) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) :
    let a := MeasureProb (preparedAAState A j) S
    let p := law hM hA j S
    (∀ z, 0 ≤ aeEstimate M z ∧ aeEstimate M z ≤ 1) ∧
    8/pi^2 ≤ chance p (fun z => |aeEstimate M z - a| ≤ radius M 1 a) ∧
    (∀ k : ℕ, 2 ≤ k → 1 - 1/(2*((k:ℝ)-1)) <
      chance p (fun z => |aeEstimate M z - a| ≤ radius M k a)) ∧
    (a = 0 → p.prob ⟨0,hM⟩ = 1) ∧
    (a = 1 → 2 ∣ M → chance p (fun z => aeEstimate M z = 1) = 1) ∧
    QueryCount (aePaddedAECircuit M A j) = M ∧
    Run (aeControlledGate M (preparedMark S)) (aePaddedAECircuit M A j) (input hM j) =
      state hM A j S := by
  intro a p
  exact ⟨fun z => ⟨sq_nonneg _,Real.sin_sq_le_one _⟩,k_one hM hA j S,
    fun _ => k_strict hM hA j S,zero_mass hM hA j S,one_mass hM hA j S,
    (padded_query_exact_M M hM A j).1,pad_same hM A j S⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Readout
