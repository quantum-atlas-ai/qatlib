/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QTeleport93.MainResults.QuditResourceCommunication

@[expose] public section

open Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuditTeleport.QdLoccModel
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Papers.QTeleport93.MainResults

/-!
# Regression anchor for the qudit resource-communication results

Strict consumers: restate the external interface of `QuditResourceCommunicationNext`
as independent propositions and prove them.
-/

set_option autoImplicit false

namespace QuantumAlgorithmRegression


/-- Counting reduction and best-guess bounds. -/
def CommunicationCountingAndGuessBounds : Prop :=
  (∀ (n : ℕ) (κ : Type) [Fintype κ], n * n ≤ Fintype.card κ →
    n * n ≤ 2 ^ qdMessageBits κ) ∧
  (∀ (n : ℕ) (_h : NeZero n) (σ : Type) [Fintype σ] [DecidableEq σ]
    (m : Fin n × Fin n → σ),
    (Function.Injective m →
      qdBestGuessMass (qdUniform n) m = 1 / ((n * n : ℕ) : ℝ)) ∧
    (¬ Function.Injective m →
      2 / ((n * n : ℕ) : ℝ) ≤ qdBestGuessMass (qdUniform n) m ∧
        qdBestGuessMass (qdUniform n) m ≤ 1) ∧
    ((∃ c : σ, ∀ o : Fin n × Fin n, m o = c) →
      qdBestGuessMass (qdUniform n) m = 1) ∧
    (∀ g : σ → Fin n × Fin n,
      qdDecodeMass (qdUniform n) m g ≤
        ((Fintype.card (Set.range m) : ℕ) : ℝ) / ((n * n : ℕ) : ℝ)))

/-- The actual branch, fixed-width messages, and the contract bundle. -/
def FixedWidthQuditCommunication : Prop :=
  (∀ (n : ℕ) (h : NeZero n),
    (∀ (rho : Operator n) (o : Fin n × Fin n),
      @quditActualBranchCore n h o rho = (1 / (n : ℂ) ^ 2) • rho) ∧
    (∀ rho : Operator n, (@quditCorrectedInstrument n h).forget.map rho = rho) ∧
    (∀ o : Fin n × Fin n,
      (quditMessage n (Nat.clog 2 n) o).length = 2 * Nat.clog 2 n ∧
        quditDecodeMessage n (Nat.clog 2 n) (quditMessage n (Nat.clog 2 n) o)
          = some o) ∧
    Function.Injective (quditMessage n (Nat.clog 2 n)) ∧
    n ≤ 2 ^ Nat.clog 2 n) ∧
  (QuditResourceMarginalConverse ∧ QuditMaxEntCharacterization ∧
    QuditMaxEntResourceTeleportation ∧ QuditPureResourceMaxEntForm ∧
    RedundantCodingReliability)

example : CommunicationCountingAndGuessBounds := by
  refine ⟨?_, ?_⟩
  · intro n κ _hκ hcard
    exact Qatlib.Papers.QTeleport93.MainResults.clause11_counting_reduce n κ hcard
  · intro n h σ _hσ _hd m
    exact Qatlib.Papers.QTeleport93.MainResults.clause11_guess_bound n h σ m

example : FixedWidthQuditCommunication := by
  refine ⟨Qatlib.Papers.QTeleport93.MainResults.clause11_actual_branch, Qatlib.Papers.QTeleport93.MainResults.clause11_contract_bundle⟩

end QuantumAlgorithmRegression
