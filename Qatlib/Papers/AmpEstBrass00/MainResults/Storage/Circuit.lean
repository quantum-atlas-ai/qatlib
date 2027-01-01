/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Storage.Encoding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Circuit semantics on an encoded sector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Storage

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17
open Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
open Qatlib.Papers.AmpEstBrass00.MainResults.Access
open Qatlib.Foundations.PureStateMath
variable {M : ℕ}


open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AmpEstBrass00.MainResults.Readout
open Finset hiding pi

variable {I J : Type} [DecidableEq J]

/-- A branch keeps every query, and acts trivially off its sector
on each fixed gate. -/
def compile (e : I ↪ J) : Circuit I → Circuit J
  | [] => []
  | .query :: c => .query :: compile e c
  | .gate U :: c => .gate (gate e U) :: compile e c

theorem counts (e : I ↪ J) (c : Circuit I) :
    QueryCount (compile e c) = QueryCount c ∧ GateCount (compile e c) = GateCount c := by
  induction c with
  | nil => exact ⟨rfl,rfl⟩
  | cons g c ih =>
    cases g <;> simp only [compile,QueryCount,GateCount,ih.1,ih.2,and_self]

variable [Fintype I] [Fintype J]

theorem preserves_action (e : I ↪ J) (c : Circuit I) (U : Matrix I I ℂ) (ψ : QState I) :
    Run (gate e U) (compile e c) (encoded e ψ) = encoded e (Run U c ψ) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons g c ih =>
    cases g <;> rw [compile,Run,Run,gate_action,ih]

theorem legal [DecidableEq I] (e : I ↪ J) (c : Circuit I) (hc : IsUnitaryCircuit c) :
    IsUnitaryCircuit (compile e c) := by
  induction c with
  | nil => exact isUnitaryCircuit_nil
  | cons g c ih =>
    cases g with
    | gate V =>
      rw [isUnitaryCircuit_gate] at hc
      exact (isUnitaryCircuit_gate _ _).mpr ⟨gate_unitary e V hc.1,ih hc.2⟩
    | query => exact (isUnitaryCircuit_query _).mpr (ih ((isUnitaryCircuit_query _).mp hc))

/-- The padded circuit has the same Born probabilities on its assigned
labels, including when the complement is counted. -/
theorem count_on_code {N : ℕ} (hN : 0 < N) (hM : 0 < M)
    (e : Wires M (Fin N) ↪ J) (b : Bool) (S : Finset (Fin N)) :
    IsUnitaryCircuit (compile e (word hN b M)) ∧
    QueryCount (compile e (word hN b M)) = M ∧
    GateCount (compile e (word hN b M)) = fixed b M ∧
    (gate e (bit M S)) ∈ Matrix.unitaryGroup J ℂ ∧
    ∀ z : Fin M, MeasureProb (Run (gate e (bit M S)) (compile e (word hN b M))
      (encoded e (input hM ⟨0,hN⟩))) ((univ.filter (fun p => p.1 = z)).map e) =
        read hN S b hM z := by
  have hc := counts e (word hN b M)
  have hh := word_cost hN b hM
  refine ⟨legal e _ (word_valid hN b hM),hc.1.trans hh.1,hc.2.trans hh.2,
    gate_unitary e _ (bit_unitary M S),?_⟩
  intro z
  rw [preserves_action,event]
  rfl

end Qatlib.Papers.AmpEstBrass00.MainResults.Storage
