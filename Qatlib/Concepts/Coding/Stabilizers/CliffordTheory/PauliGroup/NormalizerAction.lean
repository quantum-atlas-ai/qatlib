/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.CliffordTheory.PauliGroup.UnitaryRepresentation
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Clifford normalizer and its binary action

Clifford operators are the unitary normalizer of the phaseful Pauli subgroup. Their
conjugation preserves the binary symplectic form. The row action for legal Hadamard,
phase, and controlled-NOT gates retains the full scalar phase of the operator.
-/

namespace Qatlib.Concepts.CliffordTheory.PauliGroup

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.CliffordTableauConstruction
open Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign

/-- The full Clifford group, including arbitrary unit-modulus global scalar phases. -/
noncomputable def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Reg n) ℂ) :=
  Subgroup.normalizer (unitaryPaulis n : Set (Matrix.unitaryGroup (Reg n) ℂ))

/-- The faithful representation identifies phaseful Paulis with their unitary image. -/
noncomputable def pauliImageEquiv (n : ℕ) : PauliElem n ≃* unitaryPaulis n :=
  MonoidHom.ofInjective (unitaryRepresentation_injective n)

/-- A Clifford unitary acts by an automorphism of the phaseful Pauli group. -/
noncomputable def pauliConjugation {n : ℕ} (U : cliffordGroup n) : MulAut (PauliElem n) :=
  let C := MulAut.conj U.val
  let h : (unitaryPaulis n).map C.toMonoidHom = unitaryPaulis n :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp U.property
  (pauliImageEquiv n).trans ((C.subgroupMap _).trans
    ((MulEquiv.subgroupCongr h).trans (pauliImageEquiv n).symm))

/-- The abstract Pauli automorphism represents physical unitary conjugation. -/
theorem op_pauliConjugation {n : ℕ} (U : cliffordGroup n) (p : PauliElem n) :
    op (pauliConjugation U p) = U.val.val * op p * U.val.valᴴ := by
  change ((pauliImageEquiv n (pauliConjugation U p)).val).val = _
  change ((pauliImageEquiv n ((pauliImageEquiv n).symm _)).val).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- Conjugation by a Clifford unitary fixes each of the four scalar Paulis. -/
theorem pauliConjugation_scalar {n : ℕ} (U : cliffordGroup n) (k : Phase4) :
    pauliConjugation U (scalarPauli n k) = scalarPauli n k := by
  apply unitaryRepresentation_injective n
  apply Subtype.ext
  change op (pauliConjugation U (scalarPauli n k)) = op (scalarPauli n k)
  rw [op_pauliConjugation]
  change U.val.val * op (⟨fun _ => .I, k⟩ : PauliElem n) * U.val.valᴴ =
    op (⟨fun _ => .I, k⟩ : PauliElem n)
  rw [op_trivial_word, Matrix.mul_smul, Matrix.smul_mul, mul_one]
  rw [show U.val.val * U.val.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.val.property]

/-- The conjugated binary label depends only on the input binary label. -/
theorem coordinates_pauliConjugation_congr {n : ℕ} (U : cliffordGroup n)
    {p q : PauliElem n} (h : coordinates n p = coordinates n q) :
    coordinates n (pauliConjugation U p) = coordinates n (pauliConjugation U q) := by
  have hs : coordinates n (p * q⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  have hh := (coordinates_eq_one_iff _).mp hs
  have hc : coordinates n (pauliConjugation U (p * q⁻¹)) = 1 := by
    rw [hh, pauliConjugation_scalar, ← hh, hs]
  simpa only [map_mul, map_inv, mul_inv_eq_one] using hc

/-- The binary linear action induced by conjugation, using any phaseful lift of a label. -/
noncomputable def binaryAction {n : ℕ} (U : cliffordGroup n) :
    Coordinates n →ₗ[ZMod 2] Coordinates n := by
  let lift (x : Coordinates n) := (coordinates_surjective n (Multiplicative.ofAdd x)).choose
  have hl (x : Coordinates n) : coordinates n (lift x) = Multiplicative.ofAdd x :=
    (coordinates_surjective n (Multiplicative.ofAdd x)).choose_spec
  exact AddMonoidHom.toZModLinearMap 2
    { toFun := fun x => (coordinates n (pauliConjugation U (lift x))).toAdd
      map_zero' := by
        have h : coordinates n (lift 0) = coordinates n (1 : PauliElem n) := by
          rw [hl, map_one, ofAdd_zero]
        have h' : coordinates n (pauliConjugation U (lift 0)) = 1 :=
          (coordinates_pauliConjugation_congr U h).trans
            ((congrArg (coordinates n) (map_one (pauliConjugation U))).trans
              (map_one (coordinates n)))
        exact (congrArg Multiplicative.toAdd h').trans toAdd_one
      map_add' := fun x y => by
        change _ = (coordinates n (pauliConjugation U (lift x)) *
          coordinates n (pauliConjugation U (lift y))).toAdd
        rw [← map_mul, ← map_mul]
        exact congrArg Multiplicative.toAdd
          (coordinates_pauliConjugation_congr U (by
            rw [hl, map_mul, hl, hl, ofAdd_add])) }

/-- On phaseful input, the binary action is the label of the conjugated Pauli. -/
theorem binaryAction_coordinates {n : ℕ} (U : cliffordGroup n) (p : PauliElem n) :
    binaryAction U (coordinates n p).toAdd = (coordinates n (pauliConjugation U p)).toAdd := by
  let x := Multiplicative.ofAdd (coordinates n p).toAdd
  unfold binaryAction
  change (coordinates n (pauliConjugation U (coordinates_surjective n x).choose)).toAdd = _
  apply congrArg Multiplicative.toAdd
  apply coordinates_pauliConjugation_congr U
  exact (coordinates_surjective n x).choose_spec.trans (ofAdd_toAdd _)

/-- Every binary label occurs under the action of a Clifford unitary. -/
theorem binaryAction_surjective {n : ℕ} (U : cliffordGroup n) :
    Function.Surjective (binaryAction U) := by
  intro x
  obtain ⟨p, hp⟩ := coordinates_surjective n (Multiplicative.ofAdd x)
  refine ⟨(coordinates n ((pauliConjugation U).symm p)).toAdd, ?_⟩
  rw [binaryAction_coordinates, MulEquiv.apply_symm_apply, hp, toAdd_ofAdd]

/-- The binary action is an invertible linear map on the X and Z coordinates. -/
noncomputable def binaryActionEquiv {n : ℕ} (U : cliffordGroup n) :
    Coordinates n ≃ₗ[ZMod 2] Coordinates n :=
  LinearEquiv.ofBijective (binaryAction U)
    ⟨Finite.injective_iff_surjective.mpr (binaryAction_surjective U), binaryAction_surjective U⟩

/-- The induced binary action preserves the alternating symplectic form. -/
theorem binaryAction_symplectic {n : ℕ} (U : cliffordGroup n) (x y : Coordinates n) :
    symplecticForm (binaryAction U x) (binaryAction U y) = symplecticForm x y := by
  obtain ⟨p, hp⟩ := coordinates_surjective n (Multiplicative.ofAdd x)
  obtain ⟨q, hq⟩ := coordinates_surjective n (Multiplicative.ofAdd y)
  have h : Commute (pauliConjugation U p) (pauliConjugation U q) ↔ Commute p q := by
    change _ * _ = _ * _ ↔ p * q = q * p
    rw [← map_mul, ← map_mul, (pauliConjugation U).injective.eq_iff]
  rw [commute_iff_symplectic, commute_iff_symplectic, ← binaryAction_coordinates,
    ← binaryAction_coordinates, hp, hq] at h
  change (_ = 0 ↔ _ = 0) at h
  rcases zmod2_eq_zero_or_one (symplecticForm (binaryAction U x) (binaryAction U y))
    with ha | ha <;> rcases zmod2_eq_zero_or_one (symplecticForm x y) with hb | hb <;>
    simp_all

/-- Each legal Hadamard, phase, or controlled-NOT gate is a member of the Clifford group. -/
noncomputable def cliffordGate {n : ℕ} (g : CliffordGate n) (hg : legalGate g) :
    cliffordGroup n := by
  let U : Matrix.unitaryGroup (Reg n) ℂ := ⟨cliffordGateOp n g, gate_unitary g hg⟩
  refine ⟨U, ?_⟩
  let : Finite (unitaryPaulis n) := Finite.of_equiv _ (pauliImageEquiv n).toEquiv
  apply Subgroup.mem_normalizer_fintype
  rintro A ⟨p, rfl⟩
  refine ⟨verifiedCliffordAction g p, Subtype.ext ?_⟩
  exact (gate_conj g hg p).symm

/-- A legal gate's phaseful normalizer action is implemented by its tableau row update. -/
theorem cliffordGate_row_conjugation {n : ℕ} (g : CliffordGate n) (hg : legalGate g) (r : Row n) :
    pauliConjugation (cliffordGate g hg) r.decode = (r.update g).decode := by
  apply unitaryRepresentation_injective n
  apply Subtype.ext
  change op (pauliConjugation (cliffordGate g hg) r.decode) = op (r.update g).decode
  rw [op_pauliConjugation, row_update_op g hg]
  rfl

end Qatlib.Concepts.CliffordTheory.PauliGroup
