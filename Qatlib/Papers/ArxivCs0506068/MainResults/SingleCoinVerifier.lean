/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ArxivCs0506068.MainResults
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.SignedQuantumMeanConsumers
public import Qatlib.Concepts.Query.Classes.QmaCompleteness.HistoryHam.QmaCompletenessRefined
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ThreeState

/-!
# The one-coin verification branches

[MarriottWatrous2005], Theorem 5.4, pp. 19–20, has Arthur apply the
second verifier or undo the first. Each branch acts on the communicated
registers while the prover retains its private register. The honest tails
response passes the all-zero test with certainty; the honest heads response
has exactly the original three-message protocol's acceptance probability.
-/

@[expose] public section

set_option autoImplicit false
open scoped Matrix ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.QmaCompleteness.HistoryHam
open Qatlib.Concepts.CountingClasses.ClassTransport
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Papers.ArxivCs0506068.MainResults
open Qatlib.Concepts.MixedFidelity.FidelityMetric

namespace Qatlib.Papers.ArxivCs0506068.MainResults

/-- The physical verification instructions are V₂ on heads and the inverse
of V₁ on tails. -/
def coinWord (P : QipProcedure) (x : List Bool) (heads : Bool) : List FiniteGateCode :=
  if heads then P.secondGate x else finiteWordAdjoint (P.firstGate x)

/-- Taking the adjoint of a legal finite word gives the adjoint of the complete
verification matrix, in the time order used by the encoded circuit. -/
private theorem adjoint_word_matrix (w : ℕ) (gs : List FiniteGateCode)
    (h : finiteWordLegal w gs = true) :
    finiteWordMatrix w (finiteWordAdjoint gs) = (finiteWordMatrix w gs)ᴴ := by
  induction gs with
  | nil => simp [finiteWordAdjoint,finiteWordMatrix]
  | cons g gs ih =>
    have hs : finiteCodeLegal w g = true ∧ finiteWordLegal w gs = true := by
      simpa [finiteWordLegal] using h
    rw [show finiteWordAdjoint (g::gs) = finiteWordAdjoint gs ++ [finiteCodeAdjoint g] by
      simp [finiteWordAdjoint],clause2Aux_finiteWordMatrix_append,ih hs.2,
      (finiteCodeAdjoint_spec w g hs.1).2]
    exact (Matrix.conjTranspose_mul _ _).symm

/-- Both public branches compile to legal unitary circuits with the exact
instruction count of the corresponding original verifier word. -/
theorem coin_word_resources (P : QipProcedure) (x : List Bool) (heads : Bool) :
    let w := P.verifierQubits x.length + P.messageQubits x.length
    let C := finiteCodeCircuit w (coinWord P x heads)
    IsUnitaryCircuit C ∧ QueryCount C=0 ∧
      GateCount C = (if heads then P.secondGate x else P.firstGate x).length := by
  dsimp only
  cases heads with
  | true => exact (finite_gate_description_rejection_unitarity_and_counts _ _).2 (P.legalSecond x)
  | false =>
    have hf := finite_gate_word_paid_adjoint_semantics _ _ (fun _ => 0) (P.legalFirst x)
    obtain ⟨hl,hq,hg⟩ := (finite_gate_description_rejection_unitarity_and_counts _ _).2 hf.1
    exact ⟨hl,hq,hg.trans hf.2.1⟩

/-- All-zero verifier outcomes in the original verifier/message/private register ordering. -/
def zeroVerifierEvent (k m l : ℕ) : Finset ((Reg k × Reg m) × Reg l) :=
  Finset.univ.filter fun p => p.1.1 = ZeroStr k

/-- Sequential application of the two communicated-register matrices leaves the
arbitrary private register untouched. -/
private theorem pair_apply_mul {k m l : ℕ} (B A : Matrix (Reg (k+m)) (Reg (k+m)) ℂ)
    (ψ : QState ((Reg k × Reg m) × Reg l)) :
    qipApplyLeft B (qipApplyLeft A ψ) = qipApplyLeft (B*A) ψ := by
  funext p
  let e := regAppendEquiv k m
  let column := fun q => ψ (e q,p.2)
  change B.mulVec (fun q => A.mulVec column (e.symm (e q))) (e.symm p.1) =
    (B*A).mulVec column (e.symm p.1)
  simp only [Equiv.symm_apply_apply,Matrix.mulVec_mulVec]

/-- A verifier initialized to zero passes the all-zero test with certainty,
including an arbitrary correlated message and private register. -/
private theorem zero_initial_probability {k m l : ℕ} (ψ : QState (Reg (m+l)))
    (hψ : Normalized ψ) :
    MeasureProb (qipInit (k := k) (m := m) (l := l) ψ) (zeroVerifierEvent k m l) = 1 := by
  classical
  rw [MeasureProb,zeroVerifierEvent,Finset.sum_filter]
  simp only [BornProb,qipInit,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (ZeroStr k)]
  · simp only [ite_true,one_mul]
    have h := (Equiv.sum_comp (regAppendEquiv m l).symm (fun q => ‖ψ q‖^2)).trans hψ
    simpa only [Fintype.sum_prod_type] using h
  · intro w _ hw
    simp [hw]
  · simp

/-- The honest prover sends the verifier part of the first-step state and
returns its message unchanged on tails. Reversing the actual first word then
passes the all-zero readout. -/
theorem honest_tails_accepts (P : QipProcedure) (x : List Bool) (S : QipStrategy P x) :
    let k := P.verifierQubits x.length
    let m := P.messageQubits x.length
    let first := qipApplyLeft (finiteWordMatrix (k+m) (P.firstGate x)) (qipInit S.ψ)
    MeasureProb (qipApplyLeft (finiteWordMatrix (k+m) (coinWord P x false)) first)
      (zeroVerifierEvent k m S.l) = 1 := by
  dsimp only
  rw [show coinWord P x false = finiteWordAdjoint (P.firstGate x) from rfl,
    adjoint_word_matrix _ _ (P.legalFirst x),pair_apply_mul]
  have hu := finiteWordMatrix_unitary _ _ (P.legalFirst x)
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose] at hu
  rw [hu]
  have he {k m l : ℕ} (ψ : QState ((Reg k × Reg m) × Reg l)) : qipApplyLeft 1 ψ = ψ := by
    funext p
    change (1 : Matrix (Reg (k+m)) (Reg (k+m)) ℂ).mulVec (fun q => ψ ((regAppendEquiv k m) q,p.2))
      ((regAppendEquiv k m).symm p.1) = _
    simp
  rw [he]
  exact zero_initial_probability _ S.hnormalized

/-- On heads the original prover acts on the message and private space; the
second word and output-bit measurement reproduce the QIP acceptance exactly. -/
theorem honest_heads_probability (P : QipProcedure) (x : List Bool) (S : QipStrategy P x) :
    let k := P.verifierQubits x.length
    let m := P.messageQubits x.length
    let first := qipApplyLeft (finiteWordMatrix (k+m) (P.firstGate x)) (qipInit S.ψ)
    MeasureProb (qipApplyLeft (finiteWordMatrix (k+m) (coinWord P x true))
      (qipApplyRight S.U first)) (qipAcceptEvent k m S.l (P.outputWire x.length)) =
      qipAcceptProb P x S := rfl

/-- The honest two-branch acceptance explicitly samples the Hadamard coin and
then executes the heads or tails word on the received registers. -/
noncomputable def honestCoinAcceptance (P : QipProcedure) (x : List Bool) (S : QipStrategy P x) : ℝ :=
  let k := P.verifierQubits x.length
  let m := P.messageQubits x.length
  let first := qipApplyLeft (finiteWordMatrix (k+m) (P.firstGate x)) (qipInit S.ψ)
  ∑ b : Bool, BornProb (ApplyGate Hadamard (Qatlib.Foundations.PureStateMath.Ket false)) b *
    (if b then MeasureProb (qipApplyLeft (finiteWordMatrix (k+m) (coinWord P x true))
      (qipApplyRight S.U first)) (qipAcceptEvent k m S.l (P.outputWire x.length))
    else MeasureProb (qipApplyLeft (finiteWordMatrix (k+m) (coinWord P x false)) first)
      (zeroVerifierEvent k m S.l))

/-- Exact completeness transformation for the honest one-bit protocol. -/
theorem honest_coin_acceptance (P : QipProcedure) (x : List Bool) (S : QipStrategy P x) :
    honestCoinAcceptance P x S = (1 + qipAcceptProb P x S)/2 := by
  simp only [honestCoinAcceptance,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,
    Qatlib.Concepts.AdversaryBounds.AdvDuality.signedMean_hadamard_born,
    honest_tails_accepts P x S,honest_heads_probability P x S]
  ring

/-- Bound the fair-coin mean when the two responses have a common verifier
marginal and their individual tests have supplied the supported-state fidelity
bounds. The outer pair may consist of distinct density operators. -/
theorem coin_fidelity_bound {D : ℕ} {ρ σ ξ : Operator D} (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hξ : IsDensityOperator ξ) {p q ε : ℝ}
    (hp : p ≤ Froot ρ σ^2) (hq : q ≤ Froot σ ξ^2) (hε : Froot ρ ξ ≤ ε) :
    (p+q)/2 ≤ 1/2 + ε/2 := by
  linarith [three_state_fidelity hρ hσ hξ]

end Qatlib.Papers.ArxivCs0506068.MainResults
