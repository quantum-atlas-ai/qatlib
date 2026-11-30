/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GWSpeedupYuan25.MainResults.ConstraintSymmetry
import Qatlib.Papers.GWSpeedupYuan25.MainResults.CostStability
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# One-qubit GW symmetry and perturbation tests

The bit-flip cost has a trivial diagonal group. Conjugating by the bit flip reverses
the computational Pauli Z moment, including for the pure zero-bit state. The perturbation
tests replace the bit flip by the same cost with a nonzero identity shift.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GWSpeedupSymmetry

open Matrix Qatlib.Papers.GWSpeedupYuan25.MainResults
open Qatlib.Papers.GWSpeedupYuan25.MainResults
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The one-qubit permutation that interchanges the two computational states. -/
private def bitFlip : Equiv.Perm (Reg 1) where
  toFun x k := !(x k)
  invFun x k := !(x k)
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp

/-- The cost matrix is the nonidentity bit-flip permutation matrix. -/
private def cost : Matrix (Reg 1) (Reg 1) ℂ := bitFlip.permMatrix ℂ

/-- Every nonempty mask of the one-qubit register is the full mask. -/
private theorem mask_eq_univ {A : Finset (Fin 1)} (h : A ≠ ∅) : A = Finset.univ := by
  obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr h
  ext j
  simpa only [Finset.mem_univ, iff_true] using (Subsingleton.elim k j ▸ hk)

/-- Conjugation by the bit flip negates the sole nonidentity diagonal Pauli. -/
private theorem bitFlip_conj_z : costᴴ * ZMat 1 Finset.univ * cost = -ZMat 1 Finset.univ := by
  rw [cost, Matrix.conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  change ZMat 1 Finset.univ (bitFlip.symm i) (bitFlip.symm j) = -ZMat 1 Finset.univ i j
  by_cases hij : i = j
  · subst j
    simp only [ZMat, Matrix.diagonal_apply, zSign, Fin.prod_univ_one]
    change (if Bool.not (i 0) then (-1 : ℂ) else 1) = -(if i 0 then -1 else 1)
    cases i 0 <;> norm_num
  · have hflip : bitFlip.symm i ≠ bitFlip.symm j := fun h => hij (bitFlip.symm.injective h)
    simp [ZMat, hij, hflip]

/-- The bit flip is a concrete moment-reversing unitary for the full one-qubit mask. -/
private theorem reversing : HasMomentReversingSymmetry cost Finset.univ := by
  refine ⟨cost, Matrix.mem_unitaryGroup_iff'.2 ?_, ?_, ?_, bitFlip_conj_z⟩
  · simp [cost, Matrix.star_eq_conjTranspose, ← Matrix.permMatrix_mul]
  · have h : costᴴ * cost = 1 := by simp [cost, ← Matrix.permMatrix_mul]
    rw [h, Matrix.one_mul]
  · intro B
    by_cases h : B = ∅
    · left
      subst B
      have hz : ZMat 1 ∅ = 1 := by
        ext i j
        simp [ZMat, zSign, Matrix.diagonal_apply, Matrix.one_apply]
      simp [hz, cost, ← Matrix.permMatrix_mul]
    · right
      rw [mask_eq_univ h]
      exact bitFlip_conj_z

/-- The computational zero-bit vector has a nonzero Pauli Z moment. -/
private def zeroBit : Reg 1 → ℂ := Pi.single (fun _ => false) 1

/-- The pure computational zero-bit state as a rank-one density matrix. -/
private def zeroState : Matrix (Reg 1) (Reg 1) ℂ := Matrix.vecMulVec zeroBit (star zeroBit)

example : ∃ σ, IsDensity σ ∧ (cost * σ).trace = (cost * zeroState).trace ∧
    (ZMat 1 Finset.univ * σ).trace = 0 := by
  have hρ : IsDensity zeroState := by
    refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
    have hd (i : Reg 1) : zeroState i i = if i = (fun _ => false) then 1 else 0 := by
      by_cases h : i = (fun _ => false) <;>
        simp [zeroState, zeroBit, Matrix.vecMulVec_apply, h]
    simp [Matrix.trace, Matrix.diag, hd]
  obtain ⟨σ, hσ, hcost, hzero, _⟩ :=
    exists_density_with_vanishing_moments {Finset.univ} (ρ := zeroState)
      (fun A hA => Finset.mem_singleton.mp hA ▸ reversing) hρ
  exact ⟨σ, hσ, hcost, hzero _ (Finset.mem_singleton_self _)⟩

example : gwValue 1 cost ∅ (1 / 3) = gwValue 1 cost (fullConstraints 1) (1 / 3) :=
  gw_value_eq_full_of_moment_symmetries cost (Set.empty_subset _) (by norm_num)
    (fun A hA => (mask_eq_univ hA.1).symm ▸ reversing)

/-- The sole Pauli label in the expansion of the bit-flip cost. -/
private def flipLabel : PauliIndex 1 := (fun _ => true, fun _ => false)

/-- The bit-flip coefficients select only the Pauli X term. -/
private def flipCoeff (p : PauliIndex 1) : ℝ := if p = flipLabel then 1 else 0

/-- The bit-flip expansion gives the same nonzero matrix as the basis permutation. -/
private theorem expand_flip : pauliExpand flipCoeff = cost := by
  unfold pauliExpand
  rw [Finset.sum_eq_single flipLabel]
  · simp [flipCoeff]
    ext i j
    have he : j = bitFlip i ↔ j 0 = Bool.not (i 0) := by
      constructor
      · intro h
        exact congrFun h 0
      · intro h
        funext k
        rw [Subsingleton.elim k (0 : Fin 1)]
        exact h
    simp only [pauliOp, flipLabel, cost, Fin.prod_univ_one, PEquiv.toMatrix_toPEquiv_apply,
      Pi.single_apply, he]
    cases i 0 <;> cases j 0 <;> simp [pauli1Mat]
  · intro p _ hp
    simp [flipCoeff, hp]
  · simp

/-- A nonzero multiple of the X label has a nonzero flip coordinate, so the span has no
nonzero diagonal label. -/
private theorem flip_diag_group : diagGroup (pauliSupport flipCoeff) = ∅ := by
  have hs : sympVec '' pauliSupport flipCoeff = {sympVec flipLabel} := by
    have h : pauliSupport flipCoeff = {flipLabel} := by
      ext p
      by_cases hp : p = flipLabel <;> simp [pauliSupport, flipCoeff, hp]
    rw [h, Set.image_singleton]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro A hA
  have hm := hA.1
  rw [pauliSpan, hs, Submodule.mem_span_singleton] at hm
  obtain ⟨r, hr⟩ := hm
  have hzero : r = 0 := by simpa [sympVec, flipLabel] using congrArg (fun v => v.1 0) hr
  have hv := congrArg (fun v => v.2 (0 : Fin 1)) hr
  have hA' : A = Finset.univ := mask_eq_univ hA.2
  simp [hzero, hA', vectorOfFinset] at hv

example : gwValue 1 cost ∅ (1 / 3) = gwValue 1 cost (fullConstraints 1) (1 / 3) := by
  simpa [expand_flip, flip_diag_group] using
    gw_value_eq_full_of_pauli_support flipCoeff (ε := 1 / 3) (by norm_num)

example : gwValue 1 cost (fullConstraints 1) 0 = lambdaMax 1 cost / ‖cost‖ := by
  have hC : ‖pauliExpand flipCoeff‖ ≠ 0 := by
    simp [expand_flip, cost, Matrix.permMatrix_l2_opNorm_eq]
  simpa [expand_flip] using gw_value_eq_spectral_of_trivial_diag_group flipCoeff hC flip_diag_group

/-- The identity shift of the bit-flip cost has Euclidean operator norm one. -/
private theorem shift_norm : ‖cost + 1 - cost‖ = 1 := by
  rw [add_comm cost 1, add_sub_cancel_right, norm_one]

example : |ugwValue 1 (cost + 1) - ugwValue 1 cost| ≤ 2 := by
  have h := abs_ugw_value_sub_le (n := 1) (cost + 1) cost
  rw [shift_norm, pow_one, mul_one] at h
  exact h

example : |quboValue 1 (cost + 1) - quboValue 1 cost| ≤ 2 := by
  have h := abs_qubo_value_sub_le (n := 1) (cost + 1) cost
  rw [shift_norm, pow_one, mul_one] at h
  exact h

end QatlibTests.GWSpeedupSymmetry
