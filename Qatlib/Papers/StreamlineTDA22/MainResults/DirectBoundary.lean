/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Networks.MpsAdaptation.MpsTransfer.Fermion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Direct-encoded boundary as a Majorana unitary corner

[StreamlineTDA22], Appendix C.2.2, uses a sum of Jordan–Wigner Majorana
operators with normalization `√N`. Selecting the source and target
simplex sectors removes the creation terms, leaving the signed
vertex-deletion boundary in the corner.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open Qatlib.Concepts.MpsAdaptation.MpsTransfer.Fermion
open scoped BigOperators

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- Unscaled Hermitian extension of the direct boundary operator. -/
def boundaryMajorana (n : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ i : Fin n, (annihilation i + creation i)

private theorem boundary_star (n : ℕ) : (boundaryMajorana n)ᴴ = boundaryMajorana n := by
  unfold boundaryMajorana
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA := (g1 n).2.1 i
  have hC : (creation i)ᴴ = annihilation i := by rw [hA, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_add, ← hA, hC, add_comm]

/-- The square of the full Majorana sum is exactly `N I`. -/
theorem boundary_square (n : ℕ) :
    boundaryMajorana n * boundaryMajorana n = (n : ℂ) • (1 : Matrix (Reg n) (Reg n) ℂ) := by
  let G (i : Fin n) := annihilation i + creation i
  have hg (i : Fin n) : G i = majoranaEven i := by simp [G, majoranaEven, add_comm]
  let D : Matrix (Reg n) (Reg n) ℂ := 1
  have hs : (∑ i : Fin n, ∑ j : Fin n, (G i * G j + G j * G i)) =
      (∑ i : Fin n, G i) * (∑ i : Fin n, G i) + (∑ i : Fin n, G i) * (∑ i : Fin n, G i) := by
    simp only [Finset.sum_add_distrib, Matrix.sum_mul, Matrix.mul_sum]
    rw [Finset.sum_comm (f := fun i j : Fin n => G j * G i)]
  have hp (i j : Fin n) : G i * G j + G j * G i = if i = j then D + D else 0 := by
    by_cases h : i = j
    · subst j
      simp only [ite_true, hg, majoranaEven_sq, D]
    · rw [ite_eq_right h, hg, hg, majoranaEven_anticommute n i j h]
  rw [show (∑ i : Fin n, ∑ j : Fin n, (G i * G j + G j * G i)) =
      (n : ℂ) • D + (n : ℂ) • D by
    simp only [hp, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_add, Nat.cast_smul_eq_nsmul]] at hs
  change (∑ i : Fin n, G i) * (∑ i : Fin n, G i) = _
  ext a b
  have h := congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M a b) hs
  simp only [Matrix.add_apply] at h
  linear_combination -(1 / 2 : ℂ) * h

/-- Normalization by the square root of the vertex count makes the
unrestricted direct-encoding matrix unitary. -/
theorem boundary_unitary {n : ℕ} (hn : 0 < n) :
    (((Real.sqrt (n : ℝ) : ℂ)⁻¹) • boundaryMajorana n) ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, boundary_star]
  rw [show star ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = (Real.sqrt (n : ℝ) : ℂ)⁻¹ by simp]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, boundary_square, smul_smul]
  have hn' : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hs : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [← hs]
  have hc : ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * (Real.sqrt (n : ℝ) : ℂ)⁻¹) *
      (Real.sqrt (n : ℝ) : ℂ) ^ 2 = 1 := by field_simp
  rw [hc, one_smul]

/-- Occupation number of a direct-encoded label. -/
def directWeight {n : ℕ} (x : Reg n) : ℕ := (Finset.univ.filter (fun i => x i)).card

private theorem weight_creation {n : ℕ} (x : Reg n) (i : Fin n) (hi : x i = false) :
    directWeight (Function.update x i true) = directWeight x + 1 := by
  unfold directWeight
  have hs : Finset.univ.filter (fun j => Function.update x i true j) =
      insert i (Finset.univ.filter (fun j => x j)) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  rw [hs, Finset.card_insert_of_notMem]
  simp [hi]

/-- Postselect membership in the indicated fixed-weight simplex sector. -/
def directCut {n : ℕ} (k : ℕ) (member : Reg n → Bool) : Matrix (Reg n) (Reg n) ℂ :=
  diagonal fun x => if directWeight x = k ∧ member x then 1 else 0

/-- Postselecting a loss of one occupied vertex discards all creation terms. -/
theorem boundary_cut {n k : ℕ} (src dst : Reg n → Bool) :
    directCut k dst * boundaryMajorana n * directCut (k + 1) src =
      directCut k dst * (∑ i : Fin n, annihilation i) * directCut (k + 1) src := by
  have hzero : directCut k dst * (∑ i : Fin n, creation i) * directCut (k + 1) src = 0 := by
    ext y x
    simp only [directCut, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sum_apply, Matrix.zero_apply]
    by_cases hy : directWeight y = k ∧ dst y
    · by_cases hx : directWeight x = k + 1 ∧ src x
      · simp only [ite_eq_left hy, ite_eq_left hx, one_mul, mul_one]
        apply Finset.sum_eq_zero
        intro i _
        have hno : ¬ (¬ x i ∧ y = Function.update x i true) := by
          rintro ⟨hi, rfl⟩
          have hw := weight_creation x i (Bool.eq_false_iff.mpr hi)
          omega
        change (if ¬ x i ∧ y = Function.update x i true then jwSign i y else 0) = 0
        rw [ite_eq_right hno]
      · simp [hx]
    · simp [hy]
  rw [boundaryMajorana, Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul, hzero, add_zero]

end Qatlib.Papers.StreamlineTDA22.MainResults
