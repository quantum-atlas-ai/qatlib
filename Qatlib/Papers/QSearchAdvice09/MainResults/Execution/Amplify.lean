/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Verify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Amplitude amplification with a paid membership check

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}
variable (e : Layout n d)

open Qatlib.Concepts.AmplitudeCore.CountedPower

/-- Run k amplification rounds, measure, verify, and if necessary
start the next procedure. The chosen word is independent of x. -/
def amplify (A : Operator d) (ha : A ∈ unitaryGroup (Fin d) ℂ)
    (z : Fin d) (k : ℕ) (P : Plan n d) :=
  prepend (preparedAACircuit A z k) (prepared_aa_actual_circuit A z ∅ k ha).1 (verify e z P)

/-- Exact probability of the branch returning the marked label. -/
def chance (A : Operator d) (z : Fin d) (k : ℕ) (x : Fin n) :=
  amplSuccessProb (Real.arcsin (Real.sqrt (MeasureProb (preparedAAState A z) {slot e x}))) k

/-- Amplitude amplification at all initial masses, with its paid
verification and the full expected cost of the failure branch. -/
theorem amplify_rule (A : Operator d) (ha : A ∈ unitaryGroup (Fin d) ℂ)
    (z : Fin d) (k : ℕ) (P : Plan n d) (x : Fin n) (u v : ℝ) :
    let p := chance e A z k x
    play (query e x) (amplify e A ha z k P) z (Ket z) x u v =
      v*(k+1:ℝ) + p*u + (1-p)*play (query e x) P z (Ket z) x u v := by
  obtain ⟨hc,hq,_,_⟩ := prepared_aa_actual_circuit A z {slot e x} k ha
  have hn := normalized_run _ (query_unitary e x) _ hc (normalized_ket z)
  have he : MeasureProb (Run (query e x) (preparedAACircuit A z k) (Ket z)) {slot e x}
      = chance e A z k x := by
    rw [marked]
    exact born_probability ha z {slot e x} k
  dsimp only
  rw [amplify,proceeded (query_unitary e x) _ _ _ _ (normalized_ket z),
    hq,verify_rule _ _ _ _ hn,he]
  ring

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
