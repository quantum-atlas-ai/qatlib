/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliAlgebra.CliffordStabilizerDimension

@[expose] public section

/-!
# The phaseful Pauli group

The Pauli words and fourth-root phases from the public Pauli algebra form a finite group.
Its tensor-product matrix representation is faithful, and its binary coordinates record
products modulo scalar phase. The same conventions apply at width zero, where the group
consists of the four scalar phases on a one-dimensional register.
-/

namespace Qatlib.Concepts.CliffordTheory.PauliGroup

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.ExactRank (BooleanVec)
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign

/-- The phaseful group uses the public Pauli product and negates the phase for inversion. -/
instance (n : ℕ) : Group (PauliElem n) where
  mul := PauliElem.mul
  one := ⟨trivialWord, 0⟩
  inv := pauliInv
  mul_assoc := pauliElem_mul_assoc'
  one_mul := pauliElem_one_mul
  mul_one := pauliElem_mul_one
  inv_mul_cancel p := by
    apply pauli_ext
    · funext i
      exact pauliMul1_self _
    · change -p.phase + p.phase + ∑ i, pauliMulPhase (p.word i) (p.word i) = 0
      simp [pauliMulPhase_self]

/-- The tensor-product Pauli operator as a homomorphism into the unitary group. -/
noncomputable def unitaryRepresentation (n : ℕ) :
    PauliElem n →* Matrix.unitaryGroup (Reg n) ℂ where
  toFun p := ⟨op p, op_unitary p⟩
  map_one' := Subtype.ext op_one
  map_mul' p q := Subtype.ext (op_mul p q)

/-- A Pauli whose operator is the identity has trivial word and trivial phase. -/
theorem eq_one_of_op_eq_one {n : ℕ} (p : PauliElem n) (h : op p = 1) : p = 1 := by
  have hw : p.word = (1 : PauliElem n).word := by
    funext i
    by_contra hi
    have ht := trace_op_eq_zero_of_word_ne n p ⟨i, hi⟩
    rw [h, Matrix.trace_one] at ht
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ht
  exact pauli_ext hw (op_eq_of_same_word (h.trans op_one.symm) hw)

/-- The physical Pauli representation is faithful, including on the empty register. -/
theorem unitaryRepresentation_injective (n : ℕ) :
    Function.Injective (unitaryRepresentation n) := by
  apply (injective_iff_map_eq_one (unitaryRepresentation n)).mpr
  intro p hp
  exact eq_one_of_op_eq_one p (congrArg Subtype.val hp)

/-- The realized Pauli subgroup of the complex unitary group. -/
noncomputable def unitaryPaulis (n : ℕ) : Subgroup (Matrix.unitaryGroup (Reg n) ℂ) :=
  (unitaryRepresentation n).range

/-- Binary shift and phase coordinates for Pauli words. -/
abbrev Coordinates (n : ℕ) := BooleanVec n × BooleanVec n

/-- Forget the scalar phase and retain the binary X and Z coordinates. -/
def coordinates (n : ℕ) : PauliElem n →* Multiplicative (Coordinates n) where
  toFun p := Multiplicative.ofAdd (symplecticVec p.word)
  map_one' := symplecticVec_trivialWord
  map_mul' p q := by
    change symplecticVec (p.mul q).word = symplecticVec p.word + symplecticVec q.word
    rw [pauliElem_mul_word, symplecticVec_mul]

/-- Binary coordinate vectors lift to phaseful Pauli elements. -/
theorem coordinates_surjective (n : ℕ) : Function.Surjective (coordinates n) := by
  intro v
  change Coordinates n at v
  obtain ⟨x, z⟩ := v
  let r : Row n := ⟨fun i => decide (x i ≠ 0), fun i => decide (z i ≠ 0), 0⟩
  refine ⟨r.decode, ?_⟩
  change symplecticVec r.decode.word = (x, z)
  apply Prod.ext <;> funext i
  · change symplecticX r.decode.word i = x i
    rw [symplecticX_apply]
    rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (z i) with hz | hz <;>
      simp [r, Row.decode, letter, siteX, hx, hz]
  · change symplecticZ r.decode.word i = z i
    rw [symplecticZ_apply]
    rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (z i) with hz | hz <;>
      simp [r, Row.decode, letter, siteZ, hx, hz]

/-- The scalar Pauli with the given fourth-root phase. -/
def scalarPauli (n : ℕ) (k : Phase4) : PauliElem n := ⟨trivialWord, k⟩

/-- Scalar Paulis multiply by adding their phase exponents modulo four. -/
theorem scalarPauli_mul (n : ℕ) (a b : Phase4) :
    scalarPauli n a * scalarPauli n b = scalarPauli n (a + b) := by
  apply pauli_ext
  · rfl
  · change a + b + ∑ _ : Fin n, pauliMulPhase .I .I = a + b
    simp [pauliMulPhase_self]

/-- Vanishing binary coordinates characterize scalar Paulis. -/
theorem coordinates_eq_one_iff {n : ℕ} (p : PauliElem n) :
    coordinates n p = 1 ↔ p = scalarPauli n p.phase := by
  change symplecticVec p.word = 0 ↔ _
  rw [symplecticVec_eq_zero_iff]
  exact ⟨fun h => pauli_ext h rfl, fun h => congrArg PauliElem.word h⟩

/-- On zero qubits the Pauli group retains precisely its four scalar phases. -/
def emptyRegisterPhases : PauliElem 0 ≃ Phase4 where
  toFun := PauliElem.phase
  invFun := scalarPauli 0
  left_inv _ := pauli_ext (funext fun i => Fin.elim0 i) rfl
  right_inv _ := rfl

/-- Two phaseful Pauli elements commute exactly when their binary symplectic pairing vanishes. -/
theorem commute_iff_symplectic {n : ℕ} (p q : PauliElem n) :
    Commute p q ↔ symplecticForm (coordinates n p).toAdd (coordinates n q).toAdd = 0 := by
  change Commute p q ↔ symplecticForm (symplecticVec p.word) (symplecticVec q.word) = 0
  rw [← op_commute_iff_symplecticVec_form_zero p q]
  constructor
  · intro h
    rw [← op_mul, ← op_mul]
    exact congrArg op h.eq
  · intro h
    exact pauliElem_mul_comm_of_op_commute h

/-- Encoding the X and Z bits and the full phase is a lossless tableau row representation. -/
def rowRepresentation (n : ℕ) : PauliElem n ≃ Row n :=
  ⟨encode, Row.decode, decode_encode, encode_decode⟩

end Qatlib.Concepts.CliffordTheory.PauliGroup
