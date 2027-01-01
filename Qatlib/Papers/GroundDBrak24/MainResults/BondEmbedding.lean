/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.BondMatrices
public import Qatlib.Papers.ManyBodySim96.MainResults.LocalAssembly
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.ElementaryCommutation

/-!
# Placing a bond on a spin register

The pair of sites in Appendix X of [GroundDBrak24] may cross the periodic
boundary. Extracting the two named bits leaves the other wires unchanged.
This realizes the bond matrix and its elementary gates on the same register.
The disjoint-bond commutation theorem applies to either parity layer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.BondEmbedding

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliYBool phaseS)
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionLift)
open Qatlib.Papers.ManyBodySim96.MainResults
open Qatlib.Papers.GroundDBrak24.MainResults.BondMatrices

variable {n : ℕ} {a b : Fin n}

/-- The untouched bits, with both addressed wires removed. -/
abbrev Spectators (a b : Fin n) := {i : Fin n // i ≠ a ∧ i ≠ b} → Bool

/-- Split out an ordered pair of distinct wires without imposing adjacency. -/
def splitPair (h : a ≠ b) : Reg n ≃ (Bool × Bool) × Spectators a b where
  toFun x := ((x a, x b), fun i => x i.val)
  invFun x i :=
    if ha : i = a then x.1.1 else if hb : i = b then x.1.2 else x.2 ⟨i, ha, hb⟩
  left_inv x := by
    funext i
    by_cases hi : i = a
    · subst i
      simp
    by_cases hj : i = b
    · subst i
      simp [hi]
    simp [hi, hj]
  right_inv x := by
    rcases x with ⟨⟨u,v⟩, z⟩
    apply Prod.ext
    · simp [h.symm]
    · funext i
      simp [i.property.1, i.property.2]

/-- A lifted matrix has zero entries between states differing on any
spectator wire. On matching spectators, its entry is the two-site entry. -/
theorem pair_entry (h : a ≠ b) (U : Bond) (x y : Reg n) :
    partitionLift (splitPair h) U x y =
      if ∀ i, i ≠ a → i ≠ b → x i = y i then U (x a, x b) (y a, y b) else 0 := by
  have he : (splitPair h x).2 = (splitPair h y).2 ↔ ∀ i, i ≠ a → i ≠ b → x i = y i := by
    constructor
    · exact fun hxy i hi hj => congrFun hxy ⟨i, hi, hj⟩
    · exact fun hxy => funext fun i => hxy i.val i.property.1 i.property.2
  change U (x a, x b) (y a, y b) *
    (1 : Matrix (Spectators a b) (Spectators a b) ℂ) (splitPair h x).2 (splitPair h y).2 = _
  simp only [Matrix.one_apply, he, mul_ite, mul_one, mul_zero]

/-- A one-site operation on the first picked bit is the ordinary wire gate. -/
theorem pair_first (h : a ≠ b) (U : Qubit) :
    partitionLift (splitPair h) (first U) = wireGate n a U := by
  ext x y
  have he : (∀ i, i ≠ a → x i = y i) ↔
      (∀ i, i ≠ a → i ≠ b → x i = y i) ∧ x b = y b := by
    constructor
    · exact fun hx => ⟨fun i hi _ => hx i hi, hx b h.symm⟩
    · rintro ⟨hx, hb⟩ i hi
      by_cases hj : i = b
      · exact hj.symm ▸ hb
      exact hx i hi hj
  rw [pair_entry, wireGate_apply, first, kronecker_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  simp only [he, ite_and]

/-- A one-site operation on the second picked bit is the ordinary wire gate. -/
theorem pair_second (h : a ≠ b) (U : Qubit) :
    partitionLift (splitPair h) (second U) = wireGate n b U := by
  ext x y
  have he : (∀ i, i ≠ b → x i = y i) ↔
      (∀ i, i ≠ a → i ≠ b → x i = y i) ∧ x a = y a := by
    constructor
    · exact fun hx => ⟨fun i _ hj => hx i hj, hx a h⟩
    · rintro ⟨hx, ha⟩ i hi
      by_cases hj : i = a
      · exact hj.symm ▸ ha
      exact hx i hj hi
  rw [pair_entry, wireGate_apply, second, kronecker_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  simp only [he, ite_and]

/-- Lifting the two-qubit controlled NOT gives the actual register update
with control `a` and target `b`. -/
theorem pair_cnot (h : a ≠ b) :
    partitionLift (splitPair h) CNOT = cnotGate n a b := by
  ext x y
  have he : x = Function.update y b (y b ^^ y a) ↔
      (∀ i, i ≠ a → i ≠ b → x i = y i) ∧ (x a, x b) = (y a, y b ^^ y a) := by
    constructor
    · rintro rfl
      exact ⟨fun i _ hi => Function.update_of_ne hi _ _,
        by rw [Function.update_self, Function.update_of_ne h]⟩
    · rintro ⟨hr, hp⟩
      obtain ⟨ha, hb⟩ := Prod.mk.inj hp
      funext i
      by_cases hi : i = b
      · subst i
        rwa [Function.update_self]
      rw [Function.update_of_ne hi]
      by_cases hj : i = a
      · exact hj.symm ▸ ha
      exact hr i hj hi
  rw [pair_entry, CNOT, cnotGate, permMatrix, permMatrix, Matrix.of_apply, Matrix.of_apply]
  by_cases hxy : x = Function.update y b (y b ^^ y a)
  · rw [ite_eq_left hxy, ite_eq_left (he.mp hxy).1]
    exact ite_eq_left (he.mp hxy).2
  · rw [ite_eq_right hxy]
    by_cases hr : ∀ i, i ≠ a → i ≠ b → x i = y i
    · rw [ite_eq_left hr]
      exact ite_eq_right (fun hp => hxy (he.mpr ⟨hr, hp⟩))
    · exact ite_eq_right hr

/-- The ordered pair realizes the physical tensor product of the two
one-site operators on an arbitrary register. -/
theorem pair_tensor (h : a ≠ b) (U V : Qubit) :
    partitionLift (splitPair h) (U ⊗ₖ V) = wireGate n a U * wireGate n b V := by
  rw [← first_mul_second, partitionLift_mul, pair_first, pair_second]

/-- The XXZ bond on two specified sites is the sum of their three Pauli products. -/
theorem pair_xxz (h : a ≠ b) (Δ : ℝ) :
    partitionLift (splitPair h) (xxz Δ) =
      wireGate n a PauliX * wireGate n b PauliX +
      wireGate n a pauliYBool * wireGate n b pauliYBool +
      (Δ : ℂ) • (wireGate n a PauliZ * wireGate n b PauliZ) := by
  rw [xxz, partitionLift_add, partitionLift_add, partitionLift_smul,
    pair_tensor, pair_tensor, pair_tensor]

/-- Hamiltonians on disjoint XXZ bonds commute. Their anisotropies can differ. -/
theorem disjoint_xxz_commute {c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (Δ Δ' : ℝ) :
    Commute (partitionLift (splitPair hab) (xxz Δ)) (partitionLift (splitPair hcd) (xxz Δ')) := by
  have hw {i j : Fin n} (hij : i ≠ j) (U V : Qubit) :
      Commute (wireGate n i U) (wireGate n j V) :=
    Qatlib.Concepts.CircuitImpl.MultiControl.source_wireGate_commute i j hij U V
  have hp (U V : Qubit) :
      Commute (wireGate n a U * wireGate n b U) (wireGate n c V * wireGate n d V) :=
    ((hw hac U V).mul_right (hw had U V)).mul_left ((hw hbc U V).mul_right (hw hbd U V))
  have ht (U : Qubit) :
      Commute (wireGate n a U * wireGate n b U) (partitionLift (splitPair hcd) (xxz Δ')) := by
    rw [pair_xxz]
    exact ((hp U PauliX).add_right (hp U pauliYBool)).add_right ((hp U PauliZ).smul_right _)
  rw [pair_xxz]
  exact ((ht PauliX).add_left (ht pauliYBool)).add_left ((ht PauliZ).smul_left _)

end Qatlib.Papers.GroundDBrak24.MainResults.BondEmbedding
