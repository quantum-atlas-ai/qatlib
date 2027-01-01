/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.EliminationCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A minimum-norm choice for a singular real QITE system

Solve A Aᵀ y = b, then return Aᵀ y. Consistency of A x = b
suffices because the two ranges agree over the reals. The result
is orthogonal to every feasible difference. This includes rank
zero and the case of an empty coefficient family. The cost counts
exact arithmetic, without a numerical conditioning assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination

open Matrix

variable {m n : ℕ}

/-- The auxiliary system and the returned solution use the same rows.
Charge the matrix product and the final matrix-vector product as well. -/
def minimum (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Run (Fin n → ℝ) :=
  (build fun i j => dot (A i) (A j)).bind fun G =>
    (solve G b).bind fun y => tabulate fun j => dot (fun i => A i j) y

/-- The returned coefficients lie in the row space. -/
theorem output (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (minimum A b).value = Aᵀ *ᵥ (solve (A * Aᵀ) b).value := by
  have h : (build fun i j => dot (A i) (A j)).value = A * Aᵀ := by
    ext i j
    rfl
  rw [minimum, Run.bind, h]
  rfl

/-- The range equality that permits using a second singular system. -/
theorem same_range (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.range (A * Aᵀ).mulVecLin = LinearMap.range A.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (Matrix.rank_self_mul_transpose A).ge
  rw [Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- A solution of the original system, even with dependent equations. -/
theorem solves {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (h : ∃ x, A *ᵥ x = b) : A *ᵥ (minimum A b).value = b := by
  have hb : b ∈ LinearMap.range (A * Aᵀ).mulVecLin := by
    rw [same_range]
    exact h
  rw [output, Matrix.mulVec_mulVec]
  exact correct hb

/-- Squared norm of a feasible vector, split into the minimum
and its squared distance from the returned vector. -/
theorem least_identity {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} (h : A *ᵥ x = b) :
    let z := (minimum A b).value
    ∑ i, x i ^ 2 = (∑ i, z i ^ 2) + ∑ i, (x i - z i)^2 := by
  intro z
  have hz : A *ᵥ z = b := solves ⟨x,h⟩
  have hd : A *ᵥ (x-z) = 0 := by rw [Matrix.mulVec_sub,h,hz,sub_self]
  have ho : z ⬝ᵥ (x-z) = 0 := by
    have he : z = Aᵀ *ᵥ (solve (A * Aᵀ) b).value := output _ _
    conv_lhs => lhs; rw [he]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hd, dotProduct_zero]
  calc
    _ = ∑ i, (z i ^ 2 + (x i - z i)^2 + 2 * (z i * (x i - z i))) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold dotProduct at ho
      simp only [Pi.sub_apply] at ho
      rw [ho,mul_zero,add_zero]

theorem least {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} (h : A *ᵥ x = b) :
    ∑ i, ((minimum A b).value i)^2 ≤ ∑ i, x i ^ 2 := by
  rw [least_identity h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact decomposition of the arithmetic count. -/
theorem minimum_work (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (minimum A b).work = m * (m * (2*n)) + ((solve (A * Aᵀ) b).work + n * (2*m)) := by
  have h : (build fun i j => dot (A i) (A j)).value = A * Aᵀ := by ext; rfl
  simp only [minimum, Run.bind, h]
  simp [build,tabulate,dot_work]

/-- At most fourteen cubic units including the minimum-norm selection.
This is a scalar operation count for the entire solve. -/
theorem minimum_cubic (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    (minimum A b).work ≤ 14 * n^3 := by
  rw [minimum_work]
  refine (Nat.add_le_add_left (Nat.add_le_add_right (cubic _ _) _) _).trans ?_
  cases n with
  | zero => simp
  | succ n => nlinarith [Nat.zero_le (n^2), Nat.zero_le (n^3)]

end Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination
