/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OneWayDanos05.MainResults.BiFlowAdjunction
public import Qatlib.Papers.OneWayDanos05.MainResults.FlowFrame
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.ExactRank.MatrixTensor

@[expose] public section

/-!
# Commutation identities for Pauli pattern operators

This module expresses local X, local Z, and dependent Z matrices as tensor products through
`pauliProductDensity`. Pointwise commutation then yields commutation of disjoint local
corrections and of dependent Z corrections with X outside their support. These are algebraic
ingredients for the one-way flow arguments in [DanosKashefi2006].

## Main statements

* `pauliProductDensity_comm`: Tensor products of two operator families commute if the
  corresponding single-qubit operators commute on every wire.
* `localZ_comm_localX_disjoint`: Local Z and local X operators commute when they act on distinct
  wires.
* `depZMatrix_comm_localX_of_not_mem`: A dependent Z correction commutes with local X on any
  wire outside its neighborhood support.

## References

* [Danos and Kashefi, 2006][DanosKashefi2006]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open scoped Classical BigOperators ComplexOrder

namespace Qatlib.Papers.OneWayDanos05.MainResults

variable {n : ℕ}

/-- The Pauli X matrix has zero diagonal entries and off-diagonal entries one. -/
theorem pauliX_apply (i j : Fin 2) : pauliX i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [pauliX]

/-- The Pauli Z matrix is diagonal with entries one and minus one. -/
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [pauliZ]

/-- The two-dimensional identity matrix has entry one exactly when its indices agree. -/
theorem one2_apply (i j : Fin 2) : (1 : Operator 2) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

/-- The Pauli X matrix squares to the identity. -/
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli Z matrix squares to the identity. -/
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pointwise equal families of single-qubit operators have equal tensor-product matrices. -/
theorem pauliProductDensity_congr {m : ℕ} {A B : Fin m → Operator 2}
    (h : ∀ k, A k = B k) : pauliProductDensity A = pauliProductDensity B := by
  ext x y
  simp only [pauliProductDensity, Matrix.of_apply]
  exact Finset.prod_congr rfl fun k _ => by rw [h k]

/-- Tensor products of two operator families commute if the corresponding single-qubit operators
commute on every wire [DanosKashefi2006]. -/
theorem pauliProductDensity_comm {m : ℕ} (A B : Fin m → Operator 2)
    (h : ∀ k, A k * B k = B k * A k) :
    pauliProductDensity A * pauliProductDensity B
      = pauliProductDensity B * pauliProductDensity A := by
  rw [pauliProductDensity_mul, pauliProductDensity_mul]
  exact pauliProductDensity_congr h

/-- A matrix commuting with both factors also commutes with their product. -/
theorem comm_mul_of_comm {X A B : Matrix (Reg n) (Reg n) ℂ}
    (hA : X * A = A * X) (hB : X * B = B * X) : X * (A * B) = (A * B) * X := by
  calc X * (A * B) = (X * A) * B := (Matrix.mul_assoc X A B).symm
    _ = (A * X) * B := by rw [hA]
    _ = A * (X * B) := Matrix.mul_assoc A X B
    _ = A * (B * X) := by rw [hB]
    _ = (A * B) * X := (Matrix.mul_assoc A B X).symm

/-- A local Z matrix is the tensor product with Pauli Z on its selected wire and identity on
every other wire. -/
theorem localZ_eq_ppd (v : Fin n) :
    localZ v = pauliProductDensity (fun k => if k = v then pauliZ else (1 : Operator 2)) := by
  ext x y
  rw [localZ, Matrix.diagonal_apply, pauliProductDensity, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, Fintype.prod_eq_single v]
    · cases hx : x v <;> simp [pauliZ_apply, boolEquivFin2]
    · intro k hk
      rw [ite_eq_right hk, one2_apply, ite_eq_left rfl]
  · rw [ite_eq_right hxy]
    symm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      by_cases hiv : i = v
      · subst hiv
        rw [ite_eq_left rfl, pauliZ_apply, ite_eq_right (fun he => hi (boolEquivFin2.injective he))]
      · rw [ite_eq_right hiv, one2_apply, ite_eq_right (fun he => hi (boolEquivFin2.injective he))])

/-- A local X matrix is the tensor product with Pauli X on its selected wire and identity on
every other wire. -/
theorem localX_eq_ppd (v : Fin n) :
    localX v = pauliProductDensity (fun k => if k = v then pauliX else (1 : Operator 2)) := by
  ext x y
  have hL : localX v x y = if x = flipBit v y then (1 : ℂ) else 0 := rfl
  rw [hL, pauliProductDensity, Matrix.of_apply]
  by_cases hxy : x = flipBit v y
  · rw [ite_eq_left hxy]
    symm
    apply Finset.prod_eq_one
    intro i _
    by_cases hiv : i = v
    · rw [ite_eq_left hiv]
      have hxv : x i = !(y i) := by
        have hh := congrFun hxy i
        rw [← hiv] at hh
        simpa [flipBit] using hh
      have hne : x i ≠ y i := by
        intro h
        rw [h] at hxv
        exact Bool.not_ne_self (y i) hxv.symm
      rw [pauliX_apply, ite_eq_right (fun he => hne (boolEquivFin2.injective he))]
    · rw [ite_eq_right hiv, one2_apply]
      have hxyi : x i = y i := by
        have hh := congrFun hxy i
        simpa [flipBit, hiv] using hh
      rw [ite_eq_left (by rw [hxyi])]
  · rw [ite_eq_right hxy]
    symm
    have hnot : ¬ (x v = !(y v) ∧ ∀ i, i ≠ v → x i = y i) := by
      rintro ⟨hv, hrest⟩
      apply hxy
      funext i
      by_cases hi : i = v
      · subst hi; simpa [flipBit] using hv
      · simp [flipBit, hi, hrest i hi]
    by_cases hvv : x v = y v
    · refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [ite_eq_left rfl, pauliX_apply, ite_eq_left (by rw [hvv])]
    · have hxv : x v = !(y v) := by cases hx : x v <;> cases hy : y v <;> simp_all
      have hnall : ¬ ∀ i, i ≠ v → x i = y i := fun h => hnot ⟨hxv, h⟩
      push Not at hnall
      obtain ⟨i, hiv, hixy⟩ := hnall
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [ite_eq_right hiv, one2_apply, ite_eq_right (fun he => hixy (boolEquivFin2.injective he))]

/-- The diagonal product of Z phases on a finite wire set equals the tensor product applying
Pauli Z on exactly those wires. -/
theorem zDiag_eq_ppd (L : Finset (Fin n)) :
    Matrix.diagonal (fun x : Reg n => ∏ k ∈ L, (if x k then (-1 : ℂ) else 1))
      = pauliProductDensity (fun k => if k ∈ L then pauliZ else (1 : Operator 2)) := by
  ext x y
  rw [Matrix.diagonal_apply, pauliProductDensity, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    symm
    have hsplit : (∏ k, (if k ∈ L then pauliZ else (1 : Operator 2))
          (boolEquivFin2 (x k)) (boolEquivFin2 (x k)))
        = ∏ k, if k ∈ L then pauliZ (boolEquivFin2 (x k)) (boolEquivFin2 (x k))
            else (1 : ℂ) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k ∈ L
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk, one2_apply, ite_eq_left rfl]
    rw [hsplit, ← Finset.prod_filter]
    rw [show Finset.univ.filter (fun k => k ∈ L) = L from by ext k; simp]
    apply Finset.prod_congr rfl
    intro k _
    rw [pauliZ_apply]
    cases hx : x k <;> simp [boolEquivFin2]
  · rw [ite_eq_right hxy]
    symm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      by_cases hiL : i ∈ L
      · rw [ite_eq_left hiL, pauliZ_apply, ite_eq_right (fun he => hi (boolEquivFin2.injective he))]
      · rw [ite_eq_right hiL, one2_apply, ite_eq_right (fun he => hi (boolEquivFin2.injective he))])

/-- The dependent Z correction is the tensor product applying Pauli Z to the neighbors of `w`
other than `v`. -/
theorem depZMatrix_eq_ppd (G : MbqcGraph n) (w v : Fin n) :
    depZMatrix G w v
      = pauliProductDensity
          (fun k => if k ∈ (nbhd G w).erase v then pauliZ else (1 : Operator 2)) := by
  unfold depZMatrix depZVal
  exact zDiag_eq_ppd ((nbhd G w).erase v)

/-- Local Z and local X operators commute when they act on distinct wires [DanosKashefi2006]. -/
theorem localZ_comm_localX_disjoint (v w : Fin n) (hvw : v ≠ w) :
    localZ v * localX w = localX w * localZ v := by
  rw [localZ_eq_ppd, localX_eq_ppd]
  apply pauliProductDensity_comm
  intro k
  by_cases hkv : k = v
  · subst hkv
    simp [hvw]
  · by_cases hkw : k = w
    · subst hkw
      simp [hkv]
    · simp [hkv, hkw]

/-- A dependent Z correction commutes with local X on any wire outside its neighborhood support
[DanosKashefi2006]. -/
theorem depZMatrix_comm_localX_of_not_mem (G : MbqcGraph n) (w v u : Fin n)
    (hu : u ∉ (nbhd G w).erase v) :
    depZMatrix G w v * localX u = localX u * depZMatrix G w v := by
  rw [depZMatrix_eq_ppd, localX_eq_ppd]
  apply pauliProductDensity_comm
  intro k
  by_cases hku : k = u
  · subst hku
    simp [hu]
  · by_cases hkz : k ∈ (nbhd G w).erase v
    · simp [hkz, hku]
    · simp [hkz, hku]

end Qatlib.Papers.OneWayDanos05.MainResults
