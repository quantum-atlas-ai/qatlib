/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Block
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm

@[expose] public section

/-!
# Controlled lifting on an initialized input sector

Lemma 5.5 of the fixed paper lifts an error estimate through a preserved
control. We first characterize the operator norm of a block diagonal map
by its individual blocks. The characterization applies to all vectors in the
data and control space, including entangled inputs. Multiplication by the
initialized sector embedding then gives the controlled and multiplexed bounds.

<https://arxiv.org/pdf/2610.05362v1#page=31>
-/

namespace Qatlib.Papers.ShallowLind26.ShallowSim

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError

set_option autoImplicit false
set_option warningAsError true

variable {C I O : Type*} [Fintype C] [DecidableEq C] [Fintype I] [Fintype O]

omit [Fintype O] in
/-- Each control fiber of a block diagonal map acts by the corresponding block. -/
private theorem block_diagonal_apply_fiber (A : C → Matrix O I ℂ)
    (v : I × C → ℂ) (i : O) (c : C) :
    (blockDiagonal A *ᵥ v) (i, c) = (A c *ᵥ fun j => v (j, c)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- A single-fiber embedding preserves the Euclidean norm. -/
private theorem control_fiber_norm {J : Type*} [Fintype J] (c : C) (v : J → ℂ) :
    ‖toEuclidean_fromVec (fun z : J × C => if z.2 = c then v z.1 else 0)‖ =
      ‖toEuclidean_fromVec v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  simp only [norm_toEuclidean_fromVec_sq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

variable [DecidableEq I]

/-- A block diagonal map obeys a nonnegative operator-norm bound exactly when every block
obeys that bound. The rows and columns of the blocks may have different dimensions. -/
theorem block_diagonal_norm_le_iff (A : C → Matrix O I ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖blockDiagonal A‖ ≤ δ ↔ ∀ c, ‖A c‖ ≤ δ := by
  constructor
  · intro h c
    apply l2_opNorm_le_of_mulVec_le hδ
    intro v
    let w : I × C → ℂ := fun z => if z.2 = c then v z.1 else 0
    have hw : blockDiagonal A *ᵥ w =
        fun z : O × C => if z.2 = c then (A c *ᵥ v) z.1 else 0 := by
      funext z
      rcases z with ⟨i, b⟩
      rw [block_diagonal_apply_fiber]
      by_cases hb : b = c
      · subst b
        simp [w]
      · simp [w, hb, Matrix.mulVec, dotProduct]
    have hnorm := l2_norm_mulVec_fromVec_le (blockDiagonal A) w
    rw [hw, control_fiber_norm] at hnorm
    have hv : ‖toEuclidean_fromVec w‖ = ‖toEuclidean_fromVec v‖ :=
      control_fiber_norm c v
    rw [hv] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    apply l2_opNorm_le_of_mulVec_le hδ
    intro v
    have hout : ‖toEuclidean_fromVec (blockDiagonal A *ᵥ v)‖ ^ 2 =
        ∑ c, ‖toEuclidean_fromVec (A c *ᵥ fun j => v (j, c))‖ ^ 2 := by
      simp only [norm_toEuclidean_fromVec_sq, Fintype.sum_prod_type, block_diagonal_apply_fiber]
      exact Finset.sum_comm
    have hin : ‖toEuclidean_fromVec v‖ ^ 2 =
        ∑ c, ‖toEuclidean_fromVec (fun j => v (j, c))‖ ^ 2 := by
      simp only [norm_toEuclidean_fromVec_sq, Fintype.sum_prod_type]
      exact Finset.sum_comm
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).1
    rw [hout, mul_pow, hin, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    rw [← mul_pow]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).2
    exact (l2_norm_mulVec_fromVec_le (A c) _).trans
      (mul_le_mul_of_nonneg_right (h c) (norm_nonneg _))

/-- Branchwise error bounds on the initialized input sector lift to a multiplexed map. -/
theorem multiplexed_error_le (U V : C → Matrix O O ℂ)
    (E : Matrix O I ℂ) (P : Matrix I I ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ c, ‖(U c - V c) * (E * P)‖ ≤ δ) :
    ‖(blockDiagonal U - blockDiagonal V) * blockDiagonal (fun _ : C => E * P)‖ ≤ δ := by
  rw [← Matrix.blockDiagonal_sub, ← Matrix.blockDiagonal_mul]
  exact (block_diagonal_norm_le_iff _ hδ).2 h

/-- The preserved Boolean control leaves its false branch idle and applies its true branch. -/
def controlledBlock [DecidableEq O] (U : Matrix O O ℂ) :
    Matrix (O × Bool) (O × Bool) ℂ :=
  blockDiagonal fun b : Bool => if b then U else 1

/-- Controlling two maps preserves their error bound on the initialized input sector. -/
theorem controlled_error_le [DecidableEq O] (U V : Matrix O O ℂ)
    (E : Matrix O I ℂ) (P : Matrix I I ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ‖(U - V) * (E * P)‖ ≤ δ) :
    ‖(controlledBlock U - controlledBlock V) * blockDiagonal (fun _ : Bool => E * P)‖ ≤ δ := by
  unfold controlledBlock
  apply multiplexed_error_le _ _ E P hδ
  intro b
  cases b
  · simpa using hδ
  · simpa using h

end Qatlib.Papers.ShallowLind26.ShallowSim
