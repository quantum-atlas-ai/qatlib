/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.Preentangled.PreentangledGraphCompiler
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

@[expose] public section

/-!
# Preentanglement and record events in local cluster networks

The finite networks are legal words of local J and distinct-wire CZ operations in
`Qatlib.Concepts.ClusterPatterns.Preentangled.GraphWord`. The two actual schedules use the
same input embedding, adaptive local measurement and Pauli-frame computation, final
correction, and output discard. Exact physical leaf exchange gives a common instrument,
including on inputs with a finite quantum reference. Record events are interpreted by
summing unnormalized densities, so zero-probability events require no division.
The model concerns ideal J/CZ patterns in [RaussendorfBriegel2000] and retains the
fixed-layout compiler's choice of fresh sites and its primitive phase gates.
-/

open Qatlib Matrix
open Qatlib.Concepts.ClusterPatterns.Preentangled
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open scoped BigOperators Classical ComplexOrder Kronecker

namespace Qatlib.Concepts.MbqcFlow.PreEntanglement

/-- The density obtained by multiplying a physical leaf operator by a scalar before applying
the leaf to the embedded joint input and discarding its spectator vertices. -/
noncomputable def phasedReferenceBranch {n L : ℕ} (pre : Bool) (gs : GraphWord n L)
    (h : GraphHistory gs) (R : ℕ) (c : ℂ)
    (X : Matrix (Fin (2^n) × Fin R) (Fin (2^n) × Fin R) ℂ) :=
  let F := graphInputFrame n L ⊗ₖ (1 : Operator R)
  let K := TensorGate (c • (graphProgramLeaf pre gs h).operator) (1 : Operator R)
  graphDiscardReference n L R (graphLayoutFinal gs) (K * (F * X * Fᴴ) * Kᴴ)

/-- A unit-modulus scalar on the physical Kraus leaf cancels before the spectator partial trace,
even when the input is entangled with a reference. -/
theorem phased_reference_branch_eq {n L : ℕ} (pre : Bool) (gs : GraphWord n L)
    (h : GraphHistory gs) (R : ℕ) (c : ℂ) (hc : ‖c‖ = 1)
    (X : Matrix (Fin (2^n) × Fin R) (Fin (2^n) × Fin R) ℂ) :
    phasedReferenceBranch pre gs h R c X = graphActualReference pre gs h R X := by
  have hK : TensorGate (c • (graphProgramLeaf pre gs h).operator) (1 : Operator R) =
      c • TensorGate (graphProgramLeaf pre gs h).operator (1 : Operator R) := by
    ext i j
    simp [TensorGate, smul_eq_mul, mul_assoc]
  unfold phasedReferenceBranch graphActualReference
  dsimp only
  rw [hK, graphConj_phase c hc]

/-- Either schedule gives the same joint output on every history, including after a
history-dependent rephasing of the physical sequential leaf. -/
theorem phased_sequential_reference_eq {n L : ℕ} (gs : GraphWord n L)
    (hlegal : networkLegal (List.ofFn gs)) (h : GraphHistory gs) (R : ℕ)
    (c : ℂ) (hc : ‖c‖ = 1)
    (X : Matrix (Fin (2^n) × Fin R) (Fin (2^n) × Fin R) ℂ) :
    phasedReferenceBranch false gs h R c X = graphActualReference true gs h R X := by
  rw [phased_reference_branch_eq false gs h R c hc]
  unfold graphActualReference
  rw [((preentangled_graph_actual_leaf_retiming n L gs hlegal).2.2 h).1]

/-- Actual joint branch semantics, with the same logical conjugation and uniform weight for
the sequential and resource-first schedules. -/
theorem network_reference_branch {n L : ℕ} (gs : GraphWord n L)
    (hlegal : networkLegal (List.ofFn gs)) (pre : Bool) (h : GraphHistory gs) (R : ℕ)
    (X : Matrix (Fin (2^n) × Fin R) (Fin (2^n) × Fin R) ℂ) :
    graphActualReference pre gs h R X = (1 / 2 : ℂ) ^ graphWireCount gs •
      (TensorGate (networkLogicalMatrix (List.ofFn gs)) (1 : Operator R) * X *
        (TensorGate (networkLogicalMatrix (List.ofFn gs)) (1 : Operator R))ᴴ) := by
  cases pre
  · have he : graphActualReference false gs h R X = graphActualReference true gs h R X := by
      unfold graphActualReference
      rw [((preentangled_graph_actual_leaf_retiming n L gs hlegal).2.2 h).1]
    rw [he, preentangled_graph_actual_reference_branch n L R gs hlegal]
  · exact preentangled_graph_actual_reference_branch n L R gs hlegal h X

/-- The shared input/output instrument for both schedules of a legal local cluster network. -/
noncomputable def networkInstrument {n L : ℕ} (gs : GraphWord n L)
    (hlegal : networkLegal (List.ofFn gs)) : Instrument (GraphHistory gs) (2^n) (2^n) :=
  (preentangled_graph_actual_cp_instrument_and_forget n L gs hlegal).choose

/-- The common instrument realizes every actual output branch of either observed program. -/
theorem network_instrument_branch {n L : ℕ} (gs : GraphWord n L)
    (hlegal : networkLegal (List.ofFn gs)) (pre : Bool) (h : GraphHistory gs)
    (ρ : Operator (2^n)) :
    (networkInstrument gs hlegal).branch h ρ = graphActualBranch pre gs h ρ := by
  unfold networkInstrument
  rw [(preentangled_graph_actual_cp_instrument_and_forget n L gs hlegal).choose_spec.1 h ρ]
  cases pre
  · unfold graphActualBranch graphActualReference
    rw [((preentangled_graph_actual_leaf_retiming n L gs hlegal).2.2 h).1]
  · rfl

/-- The actual output density for a finite event specified by the retained complete histories. -/
noncomputable def networkEventDensity {n L : ℕ} (pre : Bool) (gs : GraphWord n L)
    (S : Finset (GraphHistory gs)) (ρ : Operator (2^n)) : Operator (2^n) :=
  ∑ h ∈ S, graphActualBranch pre gs h ρ

/-- The retained event's density, with reference, is the logical output scaled by the
number of retained histories times the common weight per history. -/
theorem network_reference_event {n L : ℕ} (gs : GraphWord n L)
    (hlegal : networkLegal (List.ofFn gs)) (pre : Bool) (S : Finset (GraphHistory gs))
    (R : ℕ) (X : Matrix (Fin (2^n) × Fin R) (Fin (2^n) × Fin R) ℂ) :
    (∑ h ∈ S, graphActualReference pre gs h R X) =
      ((S.card : ℂ) * (1 / 2 : ℂ) ^ graphWireCount gs) •
        (TensorGate (networkLogicalMatrix (List.ofFn gs)) (1 : Operator R) * X *
          (TensorGate (networkLogicalMatrix (List.ofFn gs)) (1 : Operator R))ᴴ) := by
  simp only [network_reference_branch gs hlegal, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- For normalized input the trace of the actual retained density is the retained
fraction of the canonical histories, for either entanglement schedule. -/
theorem network_event_probability {n L : ℕ} (gs : GraphWord n L)
    (hlegal : networkLegal (List.ofFn gs)) (pre : Bool) (S : Finset (GraphHistory gs))
    (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ) :
    (Matrix.trace (networkEventDensity pre gs S ρ)).re =
      (S.card : ℝ) * (1 / 2 : ℝ) ^ graphWireCount gs := by
  unfold networkEventDensity
  simp only [← network_instrument_branch gs hlegal pre, Matrix.trace_sum, Complex.re_sum]
  change (∑ h ∈ S, instrumentProb (networkInstrument gs hlegal) ρ h) = _
  have hp := (preentangled_graph_actual_cp_instrument_and_forget n L gs hlegal).choose_spec.2.1 ρ hρ
  change ∀ h, instrumentProb (networkInstrument gs hlegal) ρ h = _ at hp
  simp only [hp, Finset.sum_const, nsmul_eq_mul]

/-- The trace norm of the unnormalized event density is its exact retained probability.
The constant per retained history is independent of the normalized input. -/
theorem network_event_trace_norm {n L : ℕ} (gs : GraphWord n L)
    (hlegal : networkLegal (List.ofFn gs)) (pre : Bool) (S : Finset (GraphHistory gs))
    (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ) :
    Matrix.traceNorm (networkEventDensity pre gs S ρ) =
      (S.card : ℝ) * (1 / 2 : ℝ) ^ graphWireCount gs := by
  have hpos : (networkEventDensity pre gs S ρ).PosSemidef := by
    unfold networkEventDensity
    simp only [← network_instrument_branch gs hlegal pre]
    exact Matrix.posSemidef_sum S (fun h _ => ((networkInstrument gs hlegal).cp h).positive hρ.1)
  have hn : Matrix.traceNorm (networkEventDensity pre gs S ρ) =
      (Matrix.trace (networkEventDensity pre gs S ρ)).re := by
    simpa using congrArg Complex.re hpos.traceNorm_eq_trace
  rw [hn, network_event_probability gs hlegal pre S ρ hρ]

/-- For subnormalized positive inputs a zero Born weight gives the zero output matrix
on both schedules, without conditioning on the record. -/
theorem network_zero_branch_transport {n L : ℕ} (gs : GraphWord n L)
    (hlegal : networkLegal (List.ofFn gs)) (pre : Bool) (h : GraphHistory gs)
    (ρ : Operator (2^n)) (hρ : ρ.PosSemidef)
    (hz : (Matrix.trace (graphActualBranch pre gs h ρ)).re = 0) :
    graphActualBranch (!pre) gs h ρ = 0 := by
  rw [← network_instrument_branch gs hlegal pre] at hz
  rw [← network_instrument_branch gs hlegal (!pre)]
  exact (instrumentProb_eq_zero_iff (networkInstrument gs hlegal) hρ h).mp hz

/-- A subsequent output filter with zero Born weight yields zero density after the
opposite schedule as well. This applies to a rank-deficient nonzero output projector
even on a history whose unfiltered density is nonzero. -/
theorem network_zero_filtered_branch_transport {n L E : ℕ} (gs : GraphWord n L)
    (hlegal : networkLegal (List.ofFn gs)) (pre : Bool) (h : GraphHistory gs)
    (ρ : Operator (2^n)) (hρ : ρ.PosSemidef) (K : Matrix (Fin E) (Fin (2^n)) ℂ)
    (hz : (Matrix.trace (K * graphActualBranch pre gs h ρ * Kᴴ)).re = 0) :
    K * graphActualBranch (!pre) gs h ρ * Kᴴ = 0 := by
  rw [← network_instrument_branch gs hlegal pre] at hz
  rw [← network_instrument_branch gs hlegal (!pre)]
  have hpos := (((networkInstrument gs hlegal).cp h).positive hρ).mul_mul_conjTranspose_same K
  apply hpos.trace_eq_zero_iff.mp
  exact Complex.ext hz (RCLike.nonneg_iff.mp hpos.trace_nonneg).2

/-- A zero-probability retained event has zero unnormalized output on every input with a
finite reference. In this ideal legal network each complete history has positive weight,
so the zero probability forces the retained set to be empty. -/
theorem network_zero_event_transport {n L : ℕ} (gs : GraphWord n L)
    (hlegal : networkLegal (List.ofFn gs)) (pre : Bool) (S : Finset (GraphHistory gs))
    (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ)
    (hz : (Matrix.trace (networkEventDensity pre gs S ρ)).re = 0) :
    S = ∅ ∧ ∀ (R : ℕ) (X : Matrix (Fin (2^n) × Fin R) (Fin (2^n) × Fin R) ℂ),
      (∑ h ∈ S, graphActualReference (!pre) gs h R X) = 0 := by
  rw [network_event_probability gs hlegal pre S ρ hρ] at hz
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ graphWireCount gs := by positivity
  have hzS : S = ∅ := Finset.card_eq_zero.mp (by
    exact_mod_cast (mul_eq_zero.mp hz).resolve_right hp.ne')
  subst S
  exact ⟨rfl, fun _ _ => Finset.sum_empty⟩

end Qatlib.Concepts.MbqcFlow.PreEntanglement
