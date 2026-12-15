/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

@[expose] public section

/-!
# Bit queries with a fixed address bit

Append a Boolean register initialized to a chosen basis bit. Reordering the
registers makes that bit part of the address of the physical Boolean oracle.
Ordinary gates leave it untouched and each logical query becomes a single
physical query. The output retains the chosen bit, and discarding it preserves
the Born probability of every event on the original registers.
-/

set_option autoImplicit false

open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Concepts.QueryModelSpace.SpaceTransport

variable {I : Type*}

/-- Move the additional Boolean register before the answer register, so it is
part of the physical address. -/
def restrictedBitOrder : ((I × Bool) × Bool) ≃ ((I × Bool) × Bool) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv := by
    rintro ⟨⟨i, answer⟩, half⟩
    rfl
  right_inv := by
    rintro ⟨⟨i, half⟩, answer⟩
    rfl

/-- Initialize the additional address bit without changing the original amplitudes. -/
noncomputable def restrictedBitState (b : Bool) (ψ : QState (I × Bool)) :
    QState ((I × Bool) × Bool) :=
  relabelState restrictedBitOrder (TensorState ψ (Ket b))

/-- Lift a logical circuit to the physical address and answer order. -/
noncomputable def restrictedBitCircuit (C : Circuit (I × Bool)) :
    Circuit ((I × Bool) × Bool) :=
  relabelCircuit restrictedBitOrder (LiftCircuit C)

/-- Realize a logical measurement event in the physical register order, allowing
both values of the additional address bit. -/
def restrictedBitEvent (S : Finset (I × Bool)) : Finset ((I × Bool) × Bool) :=
  (S ×ˢ (Finset.univ : Finset Bool)).map restrictedBitOrder.toEmbedding

/-- Membership in the physical event depends only on the original address and answer. -/
@[simp] theorem mem_restrictedBitEvent {S : Finset (I × Bool)} {i : I} {half answer : Bool} :
    ((i, half), answer) ∈ restrictedBitEvent S ↔ (i, answer) ∈ S := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨⟨⟨j, a⟩, k⟩, hj, hEq⟩
    change ((j, k), a) = ((i, half), answer) at hEq
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
    exact (Finset.mem_product.mp hj).1
  · intro h
    exact Finset.mem_map.mpr ⟨((i, answer), half),
      Finset.mem_product.mpr ⟨h, Finset.mem_univ half⟩, rfl⟩

/-- One logical query is compiled to one ordinary physical query instruction. -/
@[simp] theorem restrictedBitCircuit_query :
    restrictedBitCircuit ([Step.query] : Circuit (I × Bool)) = [Step.query] := rfl

variable [Fintype I] [DecidableEq I]

/-- Each query is retained under lifting and reordering. -/
theorem queryCount_restrictedBitCircuit (C : Circuit (I × Bool)) :
    QueryCount (restrictedBitCircuit C) = QueryCount C :=
  ((relabelCircuit_legality_resources restrictedBitOrder (LiftCircuit C)).2.1).trans
    (queryCount_liftCircuit C)

/-- The lifted ordinary gates are unitary whenever the original gates are unitary. -/
theorem isUnitaryCircuit_restrictedBitCircuit {C : Circuit (I × Bool)}
    (hC : IsUnitaryCircuit C) : IsUnitaryCircuit (restrictedBitCircuit C) :=
  (relabelCircuit_legality_resources restrictedBitOrder (LiftCircuit C)).1.mpr hC.lift

omit [DecidableEq I] in
/-- Adding a fixed address bit and reordering the registers preserves normalization. -/
theorem normalized_restrictedBitState (b : Bool) {ψ : QState (I × Bool)}
    (hψ : Normalized ψ) : Normalized (restrictedBitState b ψ) :=
  normalized_relabelState _ (normalized_tensorState hψ (normalized_ket b))

/-- A physical bit query leaves the fixed address bit in place and performs the
restricted answer-bit flip on the original registers. -/
theorem applyGate_bitOracleOn_restrictedBitState (g : I × Bool → Bool) (b : Bool)
    (ψ : QState (I × Bool)) :
    ApplyGate (BitOracleOn g) (restrictedBitState b ψ) =
      restrictedBitState b (ApplyGate (BitOracleOn (fun i => g (i, b))) ψ) := by
  funext p
  rcases p with ⟨⟨i, half⟩, answer⟩
  rw [applyGate_bitOracleOn]
  change ψ (i, answer ^^ g (i, half)) * Ket b half =
    ApplyGate (BitOracleOn (fun j => g (j, b))) ψ (i, answer) * Ket b half
  rw [applyGate_bitOracleOn]
  by_cases h : half = b
  · subst half
    rfl
  · simp [Ket, h]

/-- The physical circuit uses the given bit oracle and returns the logical execution
together with the unchanged, fixed address bit. This holds for every input vector. -/
theorem run_restrictedBitCircuit (g : I × Bool → Bool) (b : Bool)
    (C : Circuit (I × Bool)) (ψ : QState (I × Bool)) :
    Run (BitOracleOn g) (restrictedBitCircuit C) (restrictedBitState b ψ) =
      restrictedBitState b (Run (BitOracleOn (fun i => g (i, b))) C ψ) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | gate U =>
      simp only [restrictedBitCircuit, liftCircuit_gate, relabelCircuit_gate, run_gate]
      rw [show ApplyGate (relabelGate restrictedBitOrder (LiftGate U))
          (restrictedBitState b ψ) = restrictedBitState b (ApplyGate U ψ) from by
        unfold restrictedBitState
        rw [applyGate_relabelGate, applyGate_liftGate]]
      exact ih _
    | query =>
      simp only [restrictedBitCircuit, liftCircuit_query, relabelCircuit_query, run_query]
      rw [applyGate_bitOracleOn_restrictedBitState]
      exact ih _

omit [Fintype I] [DecidableEq I] in
/-- The physical readout of an event on the original registers keeps its Born
probability when the added address bit is ignored. -/
theorem measureProb_restrictedBitState (b : Bool) (ψ : QState (I × Bool))
    (S : Finset (I × Bool)) :
    MeasureProb (restrictedBitState b ψ) (restrictedBitEvent S) = MeasureProb ψ S := by
  unfold restrictedBitState restrictedBitEvent
  rw [measureProb_relabelState]
  exact measureProb_tensorState_left (normalized_ket b) ψ S

/-- After physical execution, any event on the original registers has exactly
its logical probability when the added address bit is ignored. -/
theorem measureProb_run_restrictedBitCircuit (g : I × Bool → Bool) (b : Bool)
    (C : Circuit (I × Bool)) (ψ : QState (I × Bool)) (S : Finset (I × Bool)) :
    MeasureProb (Run (BitOracleOn g) (restrictedBitCircuit C) (restrictedBitState b ψ))
      (restrictedBitEvent S) =
      MeasureProb (Run (BitOracleOn (fun i => g (i, b))) C ψ) S := by
  rw [run_restrictedBitCircuit, measureProb_restrictedBitState]

end Qatlib.Concepts.QueryModelSpace.SpaceTransport
