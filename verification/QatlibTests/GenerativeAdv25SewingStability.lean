/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GenerativeAdv25.MainResults.SewingStability

/-!
# Concrete Pauli sewing consumers

Test the spectral and diamond estimates with distinct two-dimensional unitaries.
The sewing factors act on two registers, and the inversion test conjugates a
phase flip by a bit flip.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Papers.GenerativeAdv25.MainResults.SewingStability
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_one_le)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm (finiteDiamondNorm)
open Qatlib.Concepts.AdaptiveCP.BranchTrace (conjBranch)

private abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
private abbrev RegisterPair := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

private def bitFlip : Qubit := !![0, 1; 1, 0]
private def phaseFlip : Qubit := !![1, 0; 0, -1]

/-- The concrete bit flip is unitary. -/
private theorem bitFlip_unitary : bitFlip ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bitFlip, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- The concrete phase flip is unitary. -/
private theorem phaseFlip_unitary : phaseFlip ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseFlip, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]

private def observable (U : Qubit) : Unit → Qubit := fun _ => (2 : ℂ) • U - 1

/-- The one-term Pauli sewing expansion recovers the input operator tensored with the identity. -/
private theorem factor_observable (U : Qubit) :
    pauliSewingFactor (observable U) (fun _ => (1 : Qubit)) = U ⊗ₖ (1 : Qubit) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [pauliSewingFactor, observable, Fintype.sum_unique, Matrix.smul_apply,
    smul_eq_mul, Matrix.add_apply, Matrix.kronecker_apply, Matrix.sub_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- The synthesized factor acts unitarily on both registers whenever its input is unitary. -/
private theorem factor_unitary (U : Qubit) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    pauliSewingFactor (observable U) (fun _ => (1 : Qubit)) ∈
      Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [factor_observable]
  have h : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, h,
    Matrix.one_kronecker_one]

/-- Conjugation by the bit flip changes the sign of the phase flip's effective unitary. -/
private theorem bitFlip_conj_observable (p : Unit) :
    bitFlip * observable phaseFlip p * bitFlipᴴ = observable (-phaseFlip) p := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, observable,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [bitFlip, phaseFlip, Matrix.one_apply]

example : 0 < ‖pauliSewingFactor (observable bitFlip) (fun _ => (1 : Qubit)) -
    pauliSewingFactor (observable phaseFlip) (fun _ => (1 : Qubit))‖ := by
  apply norm_pos_iff.mpr
  rw [sub_ne_zero, factor_observable, factor_observable]
  intro h
  have h00 := congrArg (fun M : RegisterPair => M (0, 0) (0, 0)) h
  norm_num [bitFlip, phaseFlip, Matrix.kronecker_apply, Matrix.one_apply] at h00

example :
    ‖pauliSewingFactor (observable bitFlip) (fun _ => (1 : Qubit)) -
        pauliSewingFactor (observable phaseFlip) (fun _ => (1 : Qubit))‖ ≤
      ‖observable bitFlip () - observable phaseFlip ()‖ / 2 := by
  simpa using pauli_sewing_factor_error (observable bitFlip) (observable phaseFlip)
    (fun _ => (1 : Qubit)) (fun _ => l2_norm_one_le)

example :
    ‖pauliSewingFactor (observable (-phaseFlip)) (fun _ => (1 : Qubit)) -
        pauliSewingFactor (observable phaseFlip) (fun _ => (1 : Qubit))‖ ≤
      ‖bitFlipᴴ * observable phaseFlip () * bitFlip - observable phaseFlip ()‖ / 2 := by
  simpa [bitFlip_conj_observable] using local_inversion_sewing_factor_error
    (observable phaseFlip) (observable phaseFlip) (fun _ => (1 : Qubit))
    bitFlip bitFlip_unitary (fun _ => l2_norm_one_le)

example :
    ‖pauliSewingFactor (observable bitFlip) (fun _ => (1 : Qubit)) -
        pauliSewingFactor (observable phaseFlip) (fun _ => (1 : Qubit))‖ ≤
      ‖observable bitFlip () - observable phaseFlip ()‖ := by
  simpa using heisenberg_sewing_spectral_bound [()]
    (fun _ => observable bitFlip) (fun _ => observable phaseFlip)
    (fun _ _ => (1 : Qubit)) (1 : RegisterPair)
    (fun _ => pauliSewingFactor (observable bitFlip) (fun _ => (1 : Qubit)))
    (fun _ => ‖observable bitFlip () - observable phaseFlip ()‖)
    l2_norm_one_le (fun _ _ _ => l2_norm_one_le)
    (fun _ _ => factor_unitary _ phaseFlip_unitary) (fun _ _ => factor_unitary _ bitFlip_unitary)
    (by simp)
    (by simp)

example :
    ‖pauliSewingFactor (observable (-phaseFlip)) (fun _ => (1 : Qubit)) -
        pauliSewingFactor (observable phaseFlip) (fun _ => (1 : Qubit))‖ ≤
      ‖bitFlipᴴ * observable phaseFlip () * bitFlip - observable phaseFlip ()‖ / 2 := by
  have hneg : -phaseFlip ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    simpa using Matrix.mem_unitaryGroup_iff.mp phaseFlip_unitary
  simpa [bitFlip_conj_observable] using local_inversion_sewing_spectral_bound [()]
    (fun _ => observable phaseFlip) (fun _ => observable phaseFlip)
    (fun _ _ => (1 : Qubit)) (1 : RegisterPair) (fun _ => bitFlip)
    (fun _ => ‖bitFlipᴴ * observable phaseFlip () * bitFlip - observable phaseFlip ()‖)
    l2_norm_one_le (fun _ _ _ => l2_norm_one_le) (fun _ _ => bitFlip_unitary)
    (fun _ _ => factor_unitary _ phaseFlip_unitary)
    (by intros; simpa only [bitFlip_conj_observable] using factor_unitary _ hneg)
    (by simp)

example : finiteDiamondNorm (conjBranch bitFlip - conjBranch phaseFlip) ≤
    ENNReal.ofReal (2 * ‖bitFlip - phaseFlip‖) :=
  sewing_dilation_diamond_bound _ _ bitFlip_unitary phaseFlip_unitary

#print axioms pauli_sewing_factor_error
#print axioms local_inversion_sewing_factor_error
#print axioms heisenberg_sewing_spectral_bound
#print axioms local_inversion_sewing_spectral_bound
#print axioms sewing_dilation_diamond_bound
