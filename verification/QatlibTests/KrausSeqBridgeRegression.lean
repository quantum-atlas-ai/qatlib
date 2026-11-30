/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.InstrumentSeq.SeqAssoc.ChannelHelpers

@[expose] public section

open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Strict consumers for the instrument-sequence ↔ executed-program bridge

The examples restate the complete literal contract independently and consume
the real implementation: the pairwise outcome-mass equations, conservation of
mass for arbitrary inputs (the oracle is unitary; unitarity of the in-program
gates is guaranteed by well-formedness), and the macro-gate/measurement/query
counts of the same run records. The first numerical example is the unit family
(a single-outcome identity Kraus family) and the second is the coordinate
projector family; neither family claims elementary gate synthesis,
variable-length outcomes, or transport of the reference state through a reset.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

namespace QatlibTests.KrausSeqBridgeRegression

open Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge
open Matrix

-- Literal contracts; no bridge output is assumed as an input.
example {d s : ℕ} (O : Qatlib.Foundations.PureStateMath.Operator d) (hO : O ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (P : Qatlib.Concepts.AdversaryBounds.AdvDuality.KrausCircuit d s) (hP : Qatlib.Concepts.AdversaryBounds.AdvDuality.krausCircuitWellFormed P) (ρ : Qatlib.Foundations.PureStateMath.Operator d) :
    ((Qatlib.Concepts.AdversaryBounds.AdvDuality.krausCircuitMixedTraces O P ρ).map Qatlib.Concepts.AdversaryBounds.AdvDuality.mixedMass).sum = (Matrix.trace ρ).re :=
  Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.krausCircuit_totalMass O hO P hP ρ

example {d s : ℕ} (O : Qatlib.Foundations.PureStateMath.Operator d) (K₁ K₂ : Fin s → Qatlib.Foundations.PureStateMath.Operator d)
    (h₁ : ∑ a, (K₁ a).conjTranspose * K₁ a = 1)
    (h₂ : ∑ b, (K₂ b).conjTranspose * K₂ b = 1)
    (ρ : Qatlib.Foundations.PureStateMath.Operator d) (a b : Fin s) :
    Qatlib.Concepts.AdversaryBounds.AdvDuality.krausCircuitEventMass O (Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.twoStepCircuit K₁ K₂) ρ
        (fun _ rec => rec = [(s, (a : ℕ)), (s, (b : ℕ))]) =
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.seqInstrument K₁ K₂ h₁ h₂) ρ (a, b) :=
  Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.twoStep_mass O K₁ K₂ h₁ h₂ ρ a b

example {d s : ℕ} (O : Qatlib.Foundations.PureStateMath.Operator d) (K₁ K₂ : Fin s → Qatlib.Foundations.PureStateMath.Operator d)
    (ρ : Qatlib.Foundations.PureStateMath.Operator d) (t : Qatlib.Concepts.AdversaryBounds.AdvDuality.MixedBranchTrace d)
    (ht : t ∈ Qatlib.Concepts.AdversaryBounds.AdvDuality.krausCircuitMixedTraces O (Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.twoStepCircuit K₁ K₂) ρ) :
    t.queries = 0 ∧ t.gates = 4 ∧ t.measurements = 2 ∧
      ∃ a b : Fin s, t.outcomes = [(s, (a : ℕ)), (s, (b : ℕ))] ∧
        t.state = Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (K₂ b) (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (K₁ a) ρ) :=
  Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.twoStep_records O K₁ K₂ ρ t ht

/-! ## Unit family: the only outcome pair carries the whole input mass -/

private def unitK : Fin 1 → Qatlib.Foundations.PureStateMath.Operator 2 := ![1]
private def ρu : Qatlib.Foundations.PureStateMath.Operator 2 := Matrix.diagonal ![1, 0]
private def Ou : Qatlib.Foundations.PureStateMath.Operator 2 := 1
/-- The identity oracle satisfies the unitary precondition. -/
private theorem hOu : Ou ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.one_mem _

/-- The exact `unitK_complete` invariant under the original hypotheses and resource conventions. -/
private theorem unitK_complete : ∑ a : Fin 1, (unitK a).conjTranspose * unitK a = 1 := by
  ext i j
  simp [unitK, Matrix.conjTranspose_one]

example : Qatlib.Concepts.AdversaryBounds.AdvDuality.krausCircuitEventMass Ou (Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.twoStepCircuit unitK unitK) ρu
    (fun _ rec => rec = [(1, 0), (1, 0)]) = 1 := by
  have h := Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.twoStep_mass Ou unitK unitK unitK_complete unitK_complete ρu 0 0
  simpa [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.seqInstrument_branch, Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_apply, unitK, ρu,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.trace_diagonal,
    Fin.sum_univ_two] using h

example : ((Qatlib.Concepts.AdversaryBounds.AdvDuality.krausCircuitMixedTraces Ou (Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.twoStepCircuit unitK unitK) ρu).map Qatlib.Concepts.AdversaryBounds.AdvDuality.mixedMass).sum = 1 := by
  rw [Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.krausCircuit_totalMass Ou hOu _
    (by exact ⟨unitK_complete, fun _ => ⟨unitK_complete, fun _ => trivial⟩⟩) ρu]
  simp only [ρu, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-! ## Coordinate projectors on one qubit -/

private def proj (b : Fin 2) : Qatlib.Foundations.PureStateMath.Operator 2 :=
  Matrix.diagonal fun i => if i = b then (1 : ℂ) else 0

private def Kp : Fin 2 → Qatlib.Foundations.PureStateMath.Operator 2 := ![proj 0, proj 1]
private def ρp : Qatlib.Foundations.PureStateMath.Operator 2 := Matrix.diagonal ![1, 0]
private def Op : Qatlib.Foundations.PureStateMath.Operator 2 := 1
/-- The identity oracle satisfies the unitary precondition. -/
private theorem hOp : Op ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.one_mem _

/-- The exact `conjTranspose_proj` invariant under the original hypotheses and resource conventions. -/
private theorem conjTranspose_proj (c : Fin 2) : (proj c).conjTranspose = proj c := by
  ext i j
  simp only [Matrix.conjTranspose_apply, proj, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    by_cases h2 : i = c
    · subst c
      simp only [ite_eq_left rfl, ite_true]
      simp [star_one]
    · simp only [ite_eq_left rfl, ite_eq_right h2, ite_false]
      simp [star_zero]
  · have h' : ¬ j = i := fun hh => h hh.symm
    simp [h, h', star_zero]

/-- The exact `proj_idem` invariant under the original hypotheses and resource conventions. -/
private theorem proj_idem (c : Fin 2) : proj c * proj c = proj c := by
  unfold proj
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    by_cases h2 : i = c
    · subst c
      simp only [ite_eq_left rfl, ite_true, mul_one]
    · simp only [ite_eq_left rfl, ite_eq_right h2, ite_false, mul_zero]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The exact `Kp_complete` invariant under the original hypotheses and resource conventions. -/
private theorem Kp_complete : ∑ a : Fin 2, (Kp a).conjTranspose * Kp a = 1 := by
  have step : ∀ a : Fin 2, (Kp a).conjTranspose * Kp a = Kp a := by
    intro a
    fin_cases a <;> simp [Kp, conjTranspose_proj, proj_idem]
  rw [show ∑ a : Fin 2, (Kp a).conjTranspose * Kp a = ∑ a : Fin 2, Kp a from
    Finset.sum_congr rfl fun a _ => step a]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Kp, proj, Fin.sum_univ_two, Matrix.one_apply]

/-- Trace of one projector-conjugated branch is the matching diagonal entry. -/
private theorem trace_conjBranch_proj (c : Fin 2) (X : Qatlib.Foundations.PureStateMath.Operator 2) :
    Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (proj c) X) = X c c := by
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_apply, conjTranspose_proj]
  have h0 : ∀ i : Fin 2, (proj c * X * proj c) i i
      = (if i = c then (1 : ℂ) else 0) * X i i * (if i = c then (1 : ℂ) else 0) := by
    intro i
    simp [proj]
  have entry : ∀ i : Fin 2, (proj c * X * proj c) i i = if i = c then X i i else 0 := by
    intro i
    rw [h0 i]
    by_cases h : i = c <;> simp [h]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_congr rfl fun i _ => entry i,
    Finset.sum_ite_eq' Finset.univ c (fun i => X i i)]
  simp

-- The joint outcome table of the executed two-step program: all mass sits on
-- the pair (0,0); mismatched pairs and the zero second diagonal contribute
-- nothing. Every pair mass is computed through the same bridge theorem.
example (a b : Fin 2) :
    Qatlib.Concepts.AdversaryBounds.AdvDuality.krausCircuitEventMass Op (Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.twoStepCircuit Kp Kp) ρp
        (fun _ rec => rec = [(2, (a : ℕ)), (2, (b : ℕ))]) =
      (if a = 0 ∧ b = 0 then (1 : ℝ) else 0) := by
  have h := Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.twoStep_mass Op Kp Kp Kp_complete Kp_complete ρp a b
  fin_cases a <;> fin_cases b <;>
    simpa [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.seqInstrument_branch, Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_apply, trace_conjBranch_proj,
      Kp, proj, ρp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply] using h

example : ((Qatlib.Concepts.AdversaryBounds.AdvDuality.krausCircuitMixedTraces Op (Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.twoStepCircuit Kp Kp) ρp).map Qatlib.Concepts.AdversaryBounds.AdvDuality.mixedMass).sum = 1 := by
  rw [Qatlib.Concepts.InstrumentSeq.SeqAssoc.KrausSeqCircuitBridge.krausCircuit_totalMass Op hOp _
    (by exact ⟨Kp_complete, fun _ => ⟨Kp_complete, fun _ => trivial⟩⟩) ρp]
  simp only [ρp, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

end QatlibTests.KrausSeqBridgeRegression
