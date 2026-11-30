/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MethodOfLines26.ParabolicBase.Source.Model
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Spectral bounds for the periodic convection–diffusion stencil

[LiangLiu2026], Lemma 21 ([arXiv:2606.03407v1](https://arxiv.org/abs/2606.03407v1)).
On a grid with at least three points, the two cyclic neighbors are distinct. Their
permutation matrices are transposes of each other. The symmetric part is the Gram
matrix of the cyclic first difference. Both bounds use the Euclidean operator norm.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.MethodOfLines26.ParabolicBase.Source

namespace Qatlib.Papers.MethodOfLines26.ParabolicBase

/-- A cyclic right neighbor is either one index higher or the first index
when starting at the last grid point. -/
private theorem cyclic_neighbor {n : ℕ} (i j : Fin (n + 3)) :
    i + 1 = j ↔ j.val = i.val + 1 ∨ (j.val = 0 ∧ i.val = n + 3 - 1) := by
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one]
  by_cases hstep : i.val + 1 < n + 3
  · rw [Nat.mod_eq_of_lt hstep]
    omega
  · have hwrap : i.val + 1 = n + 3 := by omega
    rw [hwrap, Nat.mod_self]
    omega

/-- The cyclic stencil is a linear combination of the identity and the
forward and backward cyclic permutation matrices. -/
private theorem cyclic_stencil_eq (n : ℕ) (α : ℝ) :
    cyclicTridiag (n + 3) α = (2 : ℝ) • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) -
      (1 + α) • (Equiv.addRight (1 : Fin (n + 3))).permMatrix ℝ -
      (1 - α) • ((Equiv.addRight (1 : Fin (n + 3))).permMatrix ℝ)ᵀ := by
  ext i j
  simp only [cyclicTridiag, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply, transpose_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Equiv.coe_addRight, cyclic_neighbor]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | ring

/-- For every periodic grid with at least three nodes and centered drift
parameter in `(-1, 1)`, the stencil and its symmetric part have Euclidean
operator norm at most four. The symmetric part is positive semidefinite. -/
theorem periodic_stencil_spectral_bounds (n : ℕ) {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    let A := cyclicTridiag (n + 3) α
    let L := (1 / 2 : ℝ) • (A + Aᵀ)
    ‖A‖ ≤ 4 ∧ L.PosSemidef ∧ ‖L‖ ≤ 4 := by
  let σ : Equiv.Perm (Fin (n + 3)) := Equiv.addRight 1
  let S : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := σ.permMatrix ℝ
  have hA : cyclicTridiag (n + 3) α = (2 : ℝ) • 1 - (1 + α) • S - (1 - α) • Sᵀ :=
    cyclic_stencil_eq n α
  have hS : ‖S‖ ≤ 1 := permMatrix_l2_opNorm_le (𝕜 := ℝ) σ
  have htranspose (A : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A
  have hST : ‖Sᵀ‖ ≤ 1 := (htranspose S).trans_le hS
  have habs₁ : ‖1 + α‖ = 1 + α := Real.norm_of_nonneg (by linarith)
  have habs₂ : ‖1 - α‖ = 1 - α := Real.norm_of_nonneg (by linarith)
  change ‖cyclicTridiag (n + 3) α‖ ≤ 4 ∧ _ ∧ _
  have hbound : ‖cyclicTridiag (n + 3) α‖ ≤ 4 := by
    rw [hA]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    rw [norm_smul, norm_smul, norm_smul, habs₁, habs₂, norm_one]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hS (show 0 ≤ 1 + α by linarith),
      mul_le_mul_of_nonneg_left hST (show 0 ≤ 1 - α by linarith)]
  refine ⟨hbound, ?_, ?_⟩
  · have hSS : S * Sᵀ = 1 := by
      change σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1
      rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
    rw [hA]
    have hgram : (1 / 2 : ℝ) •
        ((2 : ℝ) • 1 - (1 + α) • S - (1 - α) • Sᵀ +
          ((2 : ℝ) • 1 - (1 + α) • S - (1 - α) • Sᵀ)ᵀ) = (1 - S) * (1 - S)ᵀ := by
      simp only [transpose_sub, transpose_smul, transpose_one, transpose_transpose,
        sub_mul, mul_sub, one_mul, mul_one, hSS]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hgram, ← conjTranspose_eq_transpose_of_trivial (1 - S)]
    exact posSemidef_self_mul_conjTranspose (1 - S)
  · calc
      ‖(1 / 2 : ℝ) • (cyclicTridiag (n + 3) α + (cyclicTridiag (n + 3) α)ᵀ)‖
          ≤ (1 / 2 : ℝ) * (‖cyclicTridiag (n + 3) α‖ + ‖(cyclicTridiag (n + 3) α)ᵀ‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ 4 := by rw [htranspose]; linarith

end Qatlib.Papers.MethodOfLines26.ParabolicBase
