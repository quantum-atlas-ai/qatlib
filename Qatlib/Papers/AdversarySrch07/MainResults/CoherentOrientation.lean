/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.OracleSimulation
import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdversarySearch.WorkspaceSearchBounds

@[expose] public section

/-!
# A coherent orientation query for cyclic ordered search

[ChildsLee2008], Section 3, identifies the ordinary ordered-search instance inside
a cyclic input by reading the last bit of the first half. The physical query first
writes that deterministic bit into an answer qubit. Two input-independent register
permutations move its complement to the half label and install the ordinary solver's
address and answer. The half label stays fixed during the solver and determines how
its readout is decoded. The entire computation is a single unitary query word.
-/

set_option autoImplicit false

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryModelSpace.SpaceTransport

namespace Qatlib.Papers.AdversarySrch07.MainResults

variable {n : ℕ} {W : Type}

/-- Workspace for the coherent reduction, including the parked ordinary query registers. -/
abbrev OrientationWorkspace (n : ℕ) (W : Type*) := W × (Fin n × Bool)

private abbrev OrdinaryRegister (n : ℕ) (W : Type*) := (Fin n × W) × Bool

private abbrev SplitRegister (n : ℕ) (W : Type*) :=
  ((Fin n × OrientationWorkspace n W) × Bool) × Bool

/-- The last ordinary address, used for the orientation query in the first half. -/
private def orientationPosition (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

/-- Insert the parked address and answer into the workspace, in ordinary register order. -/
private def orientationWorkOrder :
    (OrdinaryRegister n W × (Fin n × Bool)) ≃ OrdinaryRegister n (OrientationWorkspace n W) where
  toFun p := ((p.1.1.1, (p.1.1.2, p.2)), p.1.2)
  invFun p := (((p.1.1, p.1.2.1), p.2), p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Arrange the ordinary solver in the parked registers while exposing the clean physical query. -/
private def orientationStartOrder :
    ((OrdinaryRegister n W × (Fin n × Bool)) × Bool) ≃ SplitRegister n W where
  toFun p := (((p.1.2.1, (p.1.1.1.2, (p.1.1.1.1, p.1.1.2))), p.1.2.2), p.2)
  invFun p := ((((p.1.1.2.2.1, p.1.1.2.1), p.1.1.2.2.2), (p.1.1.1, p.1.2)), p.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exchange the physical address position and answer with the parked solver registers. -/
private def exchangeSolverRegisters (p : SplitRegister n W) : SplitRegister n W :=
  (((p.1.1.2.2.1, (p.1.1.2.1, (p.1.1.1, p.2))), p.1.2), p.1.1.2.2.2)

/-- The exchange of the two address-answer pairs is an involution. -/
private theorem exchange_solver_registers_involutive :
    Function.Involutive (exchangeSolverRegisters (n := n) (W := W)) := fun _ => rfl

/-- Move the stored orientation complement into the address half by swapping the two bits. -/
private def installHalfLabel (p : SplitRegister n W) : SplitRegister n W :=
  (((p.1.1.1, (p.1.1.2.1, (p.1.1.2.2.1, p.1.2))), p.1.1.2.2.2), p.2)

/-- Installing the half label swaps two bits and hence is an involution. -/
private theorem install_half_label_involutive :
    Function.Involutive (installHalfLabel (n := n) (W := W)) := fun _ => rfl

variable [Fintype W] [DecidableEq W]

/-- Initial split-layout state with the fixed address and the physical answer set to one. -/
private noncomputable def orientationStart (hn : 0 < n) (ψ : QState (OrdinaryRegister n W)) :
    QState (SplitRegister n W) :=
  relabelState orientationStartOrder
    (TensorState (TensorState ψ (Ket (orientationPosition hn, false))) (Ket true))

/-- The solver state with its two unused workspace registers returned to a fixed ket. -/
private noncomputable def orientationSolverState (hn : 0 < n)
    (ψ : QState (OrdinaryRegister n W)) : QState (OrdinaryRegister n (OrientationWorkspace n W)) :=
  relabelState orientationWorkOrder (TensorState ψ (Ket (orientationPosition hn, false)))

/-- The prefix makes one real oracle call and then applies the two known register exchanges. -/
private noncomputable def orientationPrefix : Circuit (SplitRegister n W) :=
  [Step.query, Step.gate (permMatrix exchangeSolverRegisters),
    Step.gate (permMatrix installHalfLabel)]

/-- The prefix writes the complement of the orientation into the half label and leaves the
solver state unchanged, with its original position and answer now available to the oracle. -/
private theorem run_orientation_prefix (hn : 0 < n) (x : Fin (2 * n))
    (ψ : QState (OrdinaryRegister n W)) :
    Run (BitOracleOn (circleWorkBit x)) orientationPrefix (orientationStart hn ψ) =
      restrictedBitState (!(circleOrientation hn x)) (orientationSolverState hn ψ) := by
  funext p
  rcases p with ⟨⟨⟨j, ⟨w, k, saved⟩⟩, half⟩, answer⟩
  simp only [orientationPrefix, run_query, run_gate, run_nil,
    applyGate_permMatrix install_half_label_involutive,
    applyGate_permMatrix exchange_solver_registers_involutive, applyGate_bitOracleOn]
  change ψ ((j, w), answer) * Ket (orientationPosition hn, false) (k, saved) *
      Ket true (half ^^ circleWorkBit x ((k, (w, j, answer)), saved)) =
    ψ ((j, w), answer) * Ket (orientationPosition hn, false) (k, saved) *
      Ket (!(circleOrientation hn x)) half
  by_cases h : (k, saved) = (orientationPosition hn, false)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    have hbit : circleWorkBit x ((orientationPosition hn, (w, j, answer)), false) =
        circleOrientation hn x := rfl
    rw [hbit]
    cases half <;> cases circleOrientation hn x <;> rfl
  · simp only [Ket, ite_eq_right h, mul_zero, zero_mul]

/-- The ordinary solver word with identity on the unused workspace coordinates. -/
private noncomputable def orientationSolverCircuit (C : Circuit (OrdinaryRegister n W)) :
    Circuit (OrdinaryRegister n (OrientationWorkspace n W)) :=
  relabelCircuit orientationWorkOrder (workspaceLiftCircuit C)

omit [Fintype W] in
/-- The padded ordinary oracle acts independently of the unused workspace coordinates. -/
private theorem orientation_solver_oracle (f : Fin n × W → Bool) :
    relabelGate orientationWorkOrder
      (TensorGate (BitOracleOn f) (1 : Matrix (Fin n × Bool) (Fin n × Bool) ℂ)) =
      BitOracleOn (fun p : Fin n × OrientationWorkspace n W => f (p.1, p.2.1)) := by
  ext row col
  obtain ⟨⟨i, u, k⟩, a⟩ := row
  obtain ⟨⟨j, v, l⟩, b⟩ := col
  change TensorGate (BitOracleOn f) (1 : Matrix (Fin n × Bool) (Fin n × Bool) ℂ)
      (((i, u), a), k) (((j, v), b), l) =
    BitOracleOn (fun p : Fin n × OrientationWorkspace n W => f (p.1, p.2.1))
      ((i, u, k), a) ((j, v, l), b)
  simp only [BitOracleOn, permMatrix, Matrix.of_apply, BitFlip, tensorGate_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h : k = l <;> simp [h]

/-- Lifting the ordinary solver preserves its execution and the fixed parked coordinates. -/
private theorem run_orientation_solver (hn : 0 < n) (f : Fin n × W → Bool)
    (C : Circuit (OrdinaryRegister n W)) (ψ : QState (OrdinaryRegister n W)) :
    Run (BitOracleOn (fun p : Fin n × OrientationWorkspace n W => f (p.1, p.2.1)))
        (orientationSolverCircuit C) (orientationSolverState hn ψ) =
      orientationSolverState hn (Run (BitOracleOn f) C ψ) := by
  have h := (run_relabelCircuit_readout orientationWorkOrder
    (TensorGate (BitOracleOn f) (1 : Matrix (Fin n × Bool) (Fin n × Bool) ℂ))
    (workspaceLiftCircuit C)
    (TensorState ψ (Ket (orientationPosition hn, false))) ∅).1
  simpa only [orientation_solver_oracle, orientationSolverCircuit, orientationSolverState,
    run_workspaceLiftCircuit] using h

/-- The one-word cyclic simulation in the native address, workspace, and answer order. -/
@[no_expose] noncomputable def coherentCircleCircuit (C : Circuit ((Fin n × W) × Bool)) :
    Circuit ((Fin (2 * n) × OrientationWorkspace n W) × Bool) :=
  relabelCircuit circleWorkRegisterEquiv
    (orientationPrefix ++ restrictedBitCircuit (orientationSolverCircuit C))

/-- The fixed native initial state for the cyclic simulation. -/
@[no_expose] noncomputable def coherentCircleState (hn : 0 < n) (ψ : QState ((Fin n × W) × Bool)) :
    QState ((Fin (2 * n) × OrientationWorkspace n W) × Bool) :=
  relabelState circleWorkRegisterEquiv (orientationStart hn ψ)

/-- Decode the ordinary output together with the retained half bit as one cyclic label. -/
def coherentCircleReadout (readout : ((Fin n × W) × Bool) → Option (Fin n))
    (p : (Fin (2 * n) × OrientationWorkspace n W) × Bool) : Option (Fin (2 * n)) :=
  let t := (circleWorkRegisterEquiv (W := OrientationWorkspace n W)).symm p
  (readout ((t.1.1.1, t.1.1.2.1), t.2)).map (fun w => encodeCircleLabel w (!t.1.2))

/-- Relabeling a state transports the probability of a predicate on basis labels. -/
private theorem measureProb_relabel_filter {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (φ : QState I) (P : J → Prop) [DecidablePred P] :
    MeasureProb (relabelState e φ) (Finset.univ.filter P) =
      MeasureProb φ (Finset.univ.filter (fun i => P (e i))) := by
  have h : (Finset.univ.filter (fun i => P (e i))).map e.toEmbedding =
      Finset.univ.filter P := by
    rw [Finset.map_filter, Finset.map_univ_equiv]
    apply Finset.filter_congr
    intro j _
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [← h, measureProb_relabelState]

/-- A basis ket in the additional register specializes any predicate to that ket's label. -/
private theorem measureProb_tensor_ket_filter {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (φ : QState I) (j : J) (P : I × J → Prop) [DecidablePred P] :
    MeasureProb (TensorState φ (Ket j)) (Finset.univ.filter P) =
      MeasureProb φ (Finset.univ.filter (fun i => P (i, j))) := by
  simp only [MeasureProb, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · simp [bornProb_tensorState, bornProb_ket]
  · intro k _ hk
    simp [bornProb_tensorState, bornProb_ket, hk]
  · simp

omit [DecidableEq W] in
/-- With the computed orientation in the half register, the compiled readout succeeds
on exactly the ordinary mark event. -/
private theorem measureProb_coherent_circle_output (hn : 0 < n) (x : Fin (2 * n))
    (φ : QState (OrdinaryRegister n W))
    (readout : OrdinaryRegister n W → Option (Fin n)) :
    MeasureProb (relabelState circleWorkRegisterEquiv
      (restrictedBitState (!(circleOrientation hn x)) (orientationSolverState hn φ)))
      (Finset.univ.filter (fun p => coherentCircleReadout readout p = some x)) =
    MeasureProb φ (Finset.univ.filter (fun p => readout p = some (decodeCircleLabel hn x).1)) := by
  rw [measureProb_relabel_filter]
  unfold restrictedBitState
  rw [measureProb_relabel_filter, measureProb_tensor_ket_filter]
  unfold orientationSolverState
  rw [measureProb_relabel_filter, measureProb_tensor_ket_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold coherentCircleReadout
  simp only [Equiv.symm_apply_apply]
  change (readout p).map (fun w => encodeCircleLabel w (!(!(circleOrientation hn x)))) = some x ↔ _
  rw [Bool.not_not]
  exact circle_readout_eq_iff hn x (readout p)

/-- The ordinary solver can be run in the half selected by the actual orientation query. -/
private theorem run_coherent_circle_circuit (hn : 0 < n) (x : Fin (2 * n))
    (C : Circuit (OrdinaryRegister n W)) (ψ : QState (OrdinaryRegister n W)) :
    Run (BitOracleOn (fun p : Fin (2 * n) × OrientationWorkspace n W => circleBit x p.1))
        (coherentCircleCircuit C) (coherentCircleState hn ψ) =
      relabelState circleWorkRegisterEquiv (restrictedBitState (!(circleOrientation hn x))
        (orientationSolverState hn
          (Run (BitOracleOn (fun p : Fin n × W => thresholdBit (decodeCircleLabel hn x).1 p.1))
            C ψ))) := by
  have hOracle : relabelGate (circleWorkRegisterEquiv (W := OrientationWorkspace n W))
      (BitOracleOn (circleWorkBit (W := OrientationWorkspace n W) x)) =
      BitOracleOn (fun p : Fin (2 * n) × OrientationWorkspace n W => circleBit x p.1) := by
    rw [← bitOracleOn_relabel_circleWork]
    exact relabelGate_symm circleWorkRegisterEquiv.symm _
  have hrun := (run_relabelCircuit_readout circleWorkRegisterEquiv
    (BitOracleOn (circleWorkBit (W := OrientationWorkspace n W) x))
    (orientationPrefix ++ restrictedBitCircuit (orientationSolverCircuit C))
    (orientationStart hn ψ) ∅).1
  rw [hOracle, ← coherentCircleState, ← coherentCircleCircuit] at hrun
  rw [hrun, run_append, run_orientation_prefix, run_restrictedBitCircuit]
  have hBits :
      (fun p : Fin n × OrientationWorkspace n W =>
        circleWorkBit x (p, !(circleOrientation hn x))) =
      fun p => (fun q : Fin n × W => thresholdBit (decodeCircleLabel hn x).1 q.1) (p.1, p.2.1) := by
    funext p
    change circleWorkBit x (p, !(circleOrientation hn x)) =
      thresholdBit (decodeCircleLabel hn x).1 p.1
    rw [threshold_bit_eq_circle hn x p.1]
    cases circleOrientation hn x <;> rfl
  rw [hBits, run_orientation_solver hn
    (fun p : Fin n × W => thresholdBit (decodeCircleLabel hn x).1 p.1) C ψ]

/-- One native unitary cyclic word uses exactly one additional query and has the
ordinary solver's success probability on each input, using a single basis readout. -/
theorem simulate_threshold_identification_coherently (hn : 0 < n)
    (C : Circuit ((Fin n × W) × Bool)) (hC : IsUnitaryCircuit C)
    (ψ : QState ((Fin n × W) × Bool)) (hψ : Normalized ψ)
    (readout : ((Fin n × W) × Bool) → Option (Fin n)) :
    IsUnitaryCircuit (coherentCircleCircuit C) ∧ Normalized (coherentCircleState hn ψ) ∧
      QueryCount (coherentCircleCircuit C) = QueryCount C + 1 ∧
      ∀ x : Fin (2 * n),
        MeasureProb (Run (BitOracleOn (fun p : Fin (2 * n) × OrientationWorkspace n W =>
          circleBit x p.1)) (coherentCircleCircuit C) (coherentCircleState hn ψ))
          (Finset.univ.filter (fun p => coherentCircleReadout readout p = some x)) =
        MeasureProb (Run (BitOracleOn (fun p : Fin n × W =>
          thresholdBit (decodeCircleLabel hn x).1 p.1)) C ψ)
          (Finset.univ.filter (fun p => readout p = some (decodeCircleLabel hn x).1)) := by
  have hLift := relabelCircuit_legality_resources orientationWorkOrder
    (workspaceLiftCircuit (W := Fin n × Bool) C)
  have hNative := relabelCircuit_legality_resources circleWorkRegisterEquiv
    (orientationPrefix ++ restrictedBitCircuit (orientationSolverCircuit C))
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hNative.1.mpr
    refine (isUnitaryCircuit_append _ _).mpr ⟨?_,
      isUnitaryCircuit_restrictedBitCircuit (hLift.1.mpr (isUnitaryCircuit_workspaceLiftCircuit hC))⟩
    simp only [orientationPrefix, isUnitaryCircuit_query, isUnitaryCircuit_gate, isUnitaryCircuit_nil,
      permMatrix_unitary exchange_solver_registers_involutive,
      permMatrix_unitary install_half_label_involutive, and_self]
  · exact normalized_relabelState _ (normalized_relabelState _
      (normalized_tensorState (normalized_tensorState hψ (normalized_ket _)) (normalized_ket _)))
  · change QueryCount (relabelCircuit circleWorkRegisterEquiv
      (orientationPrefix ++ restrictedBitCircuit (orientationSolverCircuit C))) = _
    rw [hNative.2.1, queryCount_append, queryCount_restrictedBitCircuit]
    unfold orientationSolverCircuit
    rw [hLift.2.1, queryCount_workspaceLiftCircuit]
    change 1 + QueryCount C = QueryCount C + 1
    omega
  · intro x
    rw [run_coherent_circle_circuit]
    exact measureProb_coherent_circle_output hn x _ readout

end Qatlib.Papers.AdversarySrch07.MainResults
