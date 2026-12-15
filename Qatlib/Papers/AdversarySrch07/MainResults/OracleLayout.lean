/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.CircleEncoding
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

@[expose] public section

/-!
# Address registers for cyclic ordered search

In [ChildsLee2008], Section 3, each circular address has an ordinary position and
a half bit. The change of basis moves between this split address and a single
cyclic address without changing the workspace or answer. It preserves the run,
readout probabilities, and query count of a bit-query word. An ordinary oracle
acts on the ordinary position and answer with identity on both spectator factors.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AdversarySrch07.MainResults

variable {n : ℕ} {W : Type*}

/-- Read the source bit at a split circular address, ignoring the workspace. -/
def circleWorkBit (x : Fin (2 * n)) (p : (Fin n × W) × Bool) : Bool :=
  circleBit x (if p.2 then secondHalf p.1.1 else firstHalf p.1.1)

/-- Combine the ordinary position and half bit into a cyclic address and retain the workspace. -/
def circleWorkAddressEquiv : ((Fin n × W) × Bool) ≃ (Fin (2 * n) × W) where
  toFun p := (circleAddressEquiv (p.1.1, p.2), p.1.2)
  invFun p := (((circleAddressEquiv.symm p.1).1, p.2), (circleAddressEquiv.symm p.1).2)
  left_inv := by
    rintro ⟨⟨j, w⟩, half⟩
    change (((circleAddressEquiv.symm (circleAddressEquiv (j, half))).1, w),
      (circleAddressEquiv.symm (circleAddressEquiv (j, half))).2) = ((j, w), half)
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨j, w⟩
    change (circleAddressEquiv (circleAddressEquiv.symm j), w) = (j, w)
    rw [Equiv.apply_symm_apply]

/-- Combine the address registers while retaining the answer bit. -/
def circleWorkRegisterEquiv :
    (((Fin n × W) × Bool) × Bool) ≃ ((Fin (2 * n) × W) × Bool) :=
  circleWorkAddressEquiv.prodCongr (Equiv.refl Bool)

/-- On basis labels, only the ordinary position and half bit participate in address assembly. -/
@[simp] theorem circleWorkRegisterEquiv_apply (j : Fin n) (w : W) (half answer : Bool) :
    circleWorkRegisterEquiv (((j, w), half), answer) =
      ((circleAddressEquiv (j, half), w), answer) := rfl

/-- Reorder the split register into the ordinary address and answer, followed by the
workspace and half bit. -/
def thresholdWorkRegisterEquiv :
    (((Fin n × W) × Bool) × Bool) ≃ ((Fin n × Bool) × (W × Bool)) where
  toFun p := ((p.1.1.1, p.2), (p.1.1.2, p.1.2))
  invFun p := (((p.1.1, p.2.1), p.2.2), p.1.2)
  left_inv := by
    rintro ⟨⟨⟨j, w⟩, half⟩, answer⟩
    rfl
  right_inv := by
    rintro ⟨⟨j, answer⟩, ⟨w, half⟩⟩
    rfl

variable [DecidableEq W]

/-- The split circular query matrix is exactly the native cyclic bit oracle in the new basis. -/
theorem bitOracleOn_relabel_circleWork (x : Fin (2 * n)) :
    relabelGate (circleWorkRegisterEquiv (W := W)).symm
        (BitOracleOn (fun p : Fin (2 * n) × W => circleBit x p.1)) =
      BitOracleOn (circleWorkBit (W := W) x) := by
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  change BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1)
      (circleWorkAddressEquiv i, a) (circleWorkAddressEquiv j, b) =
    BitOracleOn (circleWorkBit (W := W) x) (i, a) (j, b)
  have hbit : circleBit x (circleWorkAddressEquiv j).1 = circleWorkBit x j := rfl
  simp only [BitOracleOn, permMatrix, Matrix.of_apply, BitFlip, Prod.mk.injEq,
    Equiv.apply_eq_iff_eq, hbit]

/-- Calling the threshold oracle on the split layout is one bare ordinary query with
identity on the work register and half bit, expressed in the split basis. -/
theorem bitOracleOn_thresholdWork (w : Fin n) :
    BitOracleOn (fun p : (Fin n × W) × Bool => thresholdBit w p.1.1) =
      relabelGate (thresholdWorkRegisterEquiv (W := W)).symm
        (TensorGate (BitOracleOn (thresholdBit w)) (1 : Matrix (W × Bool) (W × Bool) ℂ)) := by
  ext row col
  rcases row with ⟨⟨⟨i, u⟩, half⟩, answer⟩
  rcases col with ⟨⟨⟨j, v⟩, otherHalf⟩, otherAnswer⟩
  change BitOracleOn (fun p : (Fin n × W) × Bool => thresholdBit w p.1.1)
      (((i, u), half), answer) (((j, v), otherHalf), otherAnswer) =
    TensorGate (BitOracleOn (thresholdBit w)) (1 : Matrix (W × Bool) (W × Bool) ℂ)
      ((i, answer), (u, half)) ((j, otherAnswer), (v, otherHalf))
  simp only [BitOracleOn, permMatrix, Matrix.of_apply, BitFlip, tensorGate_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hwork : u = v <;> by_cases hhalf : half = otherHalf <;> simp [hwork, hhalf]

variable [Fintype W]

/-- Relabeling the native circuit, oracle and initial state transports its entire run to
the split layout. -/
theorem run_splitCircleCircuit (x : Fin (2 * n))
    (C : Circuit ((Fin (2 * n) × W) × Bool)) (ψ : QState ((Fin (2 * n) × W) × Bool)) :
    Run (BitOracleOn (circleWorkBit (W := W) x))
        (relabelCircuit circleWorkRegisterEquiv.symm C)
        (relabelState circleWorkRegisterEquiv.symm ψ) =
      relabelState circleWorkRegisterEquiv.symm
        (Run (BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1)) C ψ) := by
  simpa only [bitOracleOn_relabel_circleWork] using
    (run_relabelCircuit_readout circleWorkRegisterEquiv.symm
      (BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1)) C ψ ∅).1

/-- A native event and its split-layout image have the same Born probability. -/
theorem measureProb_run_splitCircleCircuit (x : Fin (2 * n))
    (C : Circuit ((Fin (2 * n) × W) × Bool)) (ψ : QState ((Fin (2 * n) × W) × Bool))
    (S : Finset ((Fin (2 * n) × W) × Bool)) :
    MeasureProb (Run (BitOracleOn (circleWorkBit (W := W) x))
        (relabelCircuit circleWorkRegisterEquiv.symm C)
        (relabelState circleWorkRegisterEquiv.symm ψ))
        (S.map circleWorkRegisterEquiv.symm.toEmbedding) =
      MeasureProb (Run (BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1)) C ψ) S := by
  simpa only [bitOracleOn_relabel_circleWork] using
    (run_relabelCircuit_readout circleWorkRegisterEquiv.symm
      (BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1)) C ψ S).2

/-- Returning a split circuit to the native circular layout preserves the probability
of the transported event. -/
theorem measureProb_run_nativeCircleCircuit (x : Fin (2 * n))
    (C : Circuit (((Fin n × W) × Bool) × Bool)) (ψ : QState (((Fin n × W) × Bool) × Bool))
    (S : Finset (((Fin n × W) × Bool) × Bool)) :
    MeasureProb (Run (BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1))
        (relabelCircuit circleWorkRegisterEquiv C)
        (relabelState circleWorkRegisterEquiv ψ))
        (S.map circleWorkRegisterEquiv.toEmbedding) =
      MeasureProb (Run (BitOracleOn (circleWorkBit (W := W) x)) C ψ) S := by
  have hOracle : relabelGate (circleWorkRegisterEquiv (W := W))
      (BitOracleOn (circleWorkBit (W := W) x)) =
      BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1) := by
    rw [← bitOracleOn_relabel_circleWork]
    exact relabelGate_symm circleWorkRegisterEquiv.symm _
  simpa only [hOracle] using
    (run_relabelCircuit_readout circleWorkRegisterEquiv
      (BitOracleOn (circleWorkBit (W := W) x)) C ψ S).2

/-- Splitting the circular address preserves circuit unitarity and query count. -/
theorem splitCircleCircuit_resources (C : Circuit ((Fin (2 * n) × W) × Bool)) :
    (IsUnitaryCircuit (relabelCircuit circleWorkRegisterEquiv.symm C) ↔ IsUnitaryCircuit C) ∧
      QueryCount (relabelCircuit circleWorkRegisterEquiv.symm C) = QueryCount C := by
  have h := relabelCircuit_legality_resources circleWorkRegisterEquiv.symm C
  exact ⟨h.1, h.2.1⟩

end Qatlib.Papers.AdversarySrch07.MainResults
