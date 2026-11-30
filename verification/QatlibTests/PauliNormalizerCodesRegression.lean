/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CliffordTheory.PauliGroup.NormalizerAction
import Qatlib.Concepts.CliffordTheory.PauliGroup.SubgroupCodes

/-!
# Pauli normalizer and stabilizer code regressions

An ordinary module exercises the phaseful conjugation API on individual gates and the
subgroup code API on explicit two-element groups. The signed CNOT example detects a
phase error that cannot be detected by checking only the binary output.
-/

namespace QatlibTests.PauliNormalizerCodesRegression

set_option warningAsError true

open Qatlib.Concepts.CliffordTheory.PauliGroup
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign

/-- The public normalizer and row interfaces agree on a signed Pauli output. -/
private theorem conj_encode {n : ℕ} (g : CliffordGate n) (hg : legalGate g) (p : PauliElem n) :
    pauliConjugation (cliffordGate g hg) p = verifiedCliffordAction g p := by
  simpa only [rowRepresentation, Equiv.coe_fn_mk, decode_encode, decode_update g hg] using
    cliffordGate_row_conjugation g hg (rowRepresentation n p)

/-- Hadamard flips the sign of the one-qubit Y operator. -/
theorem hadamard_conjugates_y :
    pauliConjugation (cliffordGate (.H (0 : Fin 1)) trivial) ⟨![.Y], 0⟩ =
      ⟨![.Y], 2⟩ :=
  (conj_encode (.H (0 : Fin 1)) trivial ⟨![.Y], 0⟩).trans vca_H_Y

/-- The phase gate conjugates Y to negative X. -/
theorem phase_conjugates_y :
    pauliConjugation (cliffordGate (.S (0 : Fin 1)) trivial) ⟨![.Y], 0⟩ =
      ⟨![.X], 2⟩ :=
  (conj_encode (.S (0 : Fin 1)) trivial ⟨![.Y], 0⟩).trans vca_S_Y

/-- Controlled-NOT sends X on the control times Z on the target to negative YY. -/
theorem cnot_conjugates_xz :
    pauliConjugation (cliffordGate (.CNOT (0 : Fin 2) 1) (by change (0 : Fin 2) ≠ 1; decide))
      ⟨![.X, .Z], 0⟩ =
      ⟨![.Y, .Y], 2⟩ := by
  rw [conj_encode, vca_cnot_XZ]

/-- The Pauli Z check on the first qubit of a nonempty register. -/
private def firstZ (n : ℕ) : PauliElem (n + 1) :=
  ⟨fun i => if i = 0 then .Z else .I, 0⟩

/-- The first-qubit Z check is an involution. -/
private theorem firstZ_sq (n : ℕ) : firstZ n * firstZ n = 1 :=
  pauliElem_herm_sq (Or.inl rfl)

/-- The first-qubit Z check has a distinct word from the identity. -/
private theorem firstZ_ne_one (n : ℕ) : firstZ n ≠ 1 := by
  intro h
  have hh := congrArg (fun p : PauliElem (n + 1) => p.word 0) h
  change (if (0 : Fin (n + 1)) = 0 then Pauli1.Z else .I) = .I at hh
  simp at hh

/-- The subgroup consisting of the identity and a single Z check. -/
private def zChecks (n : ℕ) : Subgroup (PauliElem (n + 1)) where
  carrier := {p | p = 1 ∨ p = firstZ n}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (firstZ_sq n)
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right (firstZ_sq n))

/-- Neither of the two elements of the check subgroup has phase exponent two. -/
private theorem minusI_not_mem_zChecks (n : ℕ) : minusI (n + 1) ∉ zChecks n := by
  rintro (h | h)
  · exact (by decide : (2 : Phase4) ≠ 0) (congrArg PauliElem.phase h)
  · exact (by decide : (2 : Phase4) ≠ 0) (congrArg PauliElem.phase h)

/-- The check subgroup has two elements. -/
private theorem card_zChecks (n : ℕ) : Nat.card (zChecks n) = 2 := by
  classical
  let e : Bool ≃ zChecks n :=
    { toFun := fun b => if b then ⟨firstZ n, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
      invFun := fun p => decide (p.val = firstZ n)
      left_inv := by intro b; cases b <;> simp [(firstZ_ne_one n).symm]
      right_inv := by
        rintro ⟨p, rfl | rfl⟩ <;> apply Subtype.ext <;> simp [(firstZ_ne_one n).symm] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- A single nonidentity Z check on two qubits leaves a two-dimensional quantum code. -/
theorem two_qubit_z_code_dimension : Module.finrank ℂ (fixedCode (zChecks 1)) = 2 := by
  have h := finrank_fixedCode_mul_card (zChecks 1) (minusI_not_mem_zChecks 1)
  rw [card_zChecks] at h
  omega

/-- The one-qubit Z check fixes a normalized state, unique up to unit global phase. -/
theorem one_qubit_z_code_unique :
    ∃ ψ : QState (Reg 1), ψ ∈ fixedCode (zChecks 0) ∧ Normalized ψ ∧
      ∀ φ : QState (Reg 1), φ ∈ fixedCode (zChecks 0) → Normalized φ →
        ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  have hs := minusI_not_mem_zChecks 0
  have h := finrank_fixedCode_mul_card (zChecks 0) hs
  rw [card_zChecks] at h
  have hdim : Module.finrank ℂ (fixedCode (zChecks 0)) = 1 := by omega
  apply unique_normalized_fixedCode (zChecks 0) hs
  obtain ⟨hb, hd⟩ := finrank_fixedCode (zChecks 0) hs
  by_contra! hne
  have hz : Module.finrank (ZMod 2) (binarySubspace (zChecks 0)) = 0 := by omega
  simp [hdim, hz] at hd

/-- The full one-qubit Pauli group contains negative identity and has zero fixed code. -/
theorem full_pauli_code_zero : fixedCode (⊤ : Subgroup (PauliElem 1)) = ⊥ :=
  fixedCode_eq_bot_of_minusI _ (Subgroup.mem_top _)

/-- The trivial subgroup on the empty register leaves a single complex dimension. -/
theorem empty_code_dimension :
    Module.finrank ℂ (fixedCode (⊥ : Subgroup (PauliElem 0))) = 1 := by
  apply finrank_fixedCode_empty
  intro h
  exact (by decide : (2 : Phase4) ≠ 0)
    (congrArg PauliElem.phase (Subgroup.mem_bot.mp h))

#print axioms unitaryRepresentation_injective
#print axioms commute_iff_symplectic
#print axioms binaryAction_symplectic
#print axioms cnot_conjugates_xz
#print axioms finrank_fixedCode
#print axioms unique_normalized_fixedCode
#print axioms one_qubit_z_code_unique

end QatlibTests.PauliNormalizerCodesRegression
