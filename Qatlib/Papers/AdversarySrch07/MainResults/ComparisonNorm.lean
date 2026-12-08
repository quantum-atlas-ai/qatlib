/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.TraceNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound.SpectralBound
import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Operator norm of the ordered-search comparison matrix

The comparison matrix in Lemma 6 of [ChildsLee2008] lies entrywise between a rank-one
matrix and a rank-two matrix. Its Euclidean operator norm is bounded below by applying
it to the second input vector and above by comparison with a positive eigenvector of
the rank-two matrix.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open Qatlib.Papers.AdversarySrch07.MainResults.TraceNorm
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound

namespace Qatlib.Papers.AdversarySrch07.MainResults.ComparisonNorm

/-- The paper's Euclidean norm is the norm of the corresponding element of Euclidean space. -/
private theorem euclidean_norm_eq_l2norm {n : ℕ} (v : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ = l2norm v := by
  rw [EuclideanSpace.norm_eq, l2norm]
  simp [Real.norm_eq_abs, sq_abs]

/-- Squaring the paper's Euclidean norm recovers the sum of the squared coordinates. -/
private theorem l2norm_sq {n : ℕ} (v : Fin n → ℝ) :
    l2norm v ^ 2 = ∑ i, v i ^ 2 := by
  rw [l2norm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))]

/-- A strictly positive vector on a nonempty finite register has strictly positive norm. -/
private theorem l2norm_pos {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i) :
    0 < l2norm v := by
  apply Real.sqrt_pos.2
  exact (sq_pos_of_pos (hv 0)).trans_le
    (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ 0))

/-- The adjacent ratio assumption places the rank-one matrix below the comparison matrix. -/
private theorem rank_one_le_comparison {n : ℕ} (v w : Fin (n + 1) → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hratio : ∀ i : Fin n, w i.castSucc / w i.succ < v i.castSucc / v i.succ)
    (i j : Fin (n + 1)) :
    v i * w j ≤ lemmaSixMatrix v w i j := by
  have hanti : StrictAnti (fun k => v k / w k) := by
    apply Fin.strictAnti_iff_succ_lt.2
    intro k
    apply (div_lt_div_iff₀ (hw k.succ) (hw k.castSucc)).2
    rw [mul_comm (v k.succ) (w k.castSucc)]
    simpa [mul_comm (v k.castSucc) (w k.succ)] using
      (div_lt_div_iff₀ (hw k.succ) (hv k.succ)).1 (hratio k)
  by_cases hij : i ≤ j
  · exact lemmaSixMatrix_ge_rankOne v w hij
  · rw [lemmaSixMatrix, ite_eq_right hij]
    exact (div_le_div_iff₀ (hw i) (hw j)).1 (hanti.antitone (le_of_not_ge hij))

/-- Applying the comparison matrix to the second vector gives the lower operator norm bound. -/
private theorem lower_norm_bound {n : ℕ} (v w : Fin (n + 1) → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hratio : ∀ i : Fin n, w i.castSucc / w i.succ < v i.castSucc / v i.succ) :
    l2norm v * l2norm w ≤ ‖lemmaSixMatrix v w‖ := by
  let M := lemmaSixMatrix v w
  have hrow (i : Fin (n + 1)) : l2norm w ^ 2 * v i ≤ (M *ᵥ w) i := by
    rw [l2norm_sq, Finset.sum_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [show w j ^ 2 * v i = (v i * w j) * w j by ring]
    exact mul_le_mul_of_nonneg_right (rank_one_le_comparison v w hv hw hratio i j) (hw j).le
  have hmono : l2norm (l2norm w ^ 2 • v) ≤ l2norm (M *ᵥ w) := by
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ => ?_
    have hnonneg := mul_nonneg (sq_nonneg (l2norm w)) (hv i).le
    exact (sq_le_sq₀ hnonneg (hnonneg.trans (hrow i))).2 (hrow i)
  have hsmul : l2norm (l2norm w ^ 2 • v) = l2norm w ^ 2 * l2norm v := by
    rw [← euclidean_norm_eq_l2norm]
    change ‖l2norm w ^ 2 • (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm v‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (l2norm w)),
      euclidean_norm_eq_l2norm]
  have hMv : l2norm (M *ᵥ w) ≤ ‖M‖ * l2norm w := by
    simpa only [euclidean_norm_eq_l2norm] using!
      M.l2_opNorm_mulVec ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm w)
  apply le_of_mul_le_mul_right _ (l2norm_pos w hw)
  rw [show l2norm v * l2norm w * l2norm w = l2norm w ^ 2 * l2norm v by ring, ← hsmul]
  exact hmono.trans hMv

/-- The sum of the two rank-one matrices supplies a positive eigenvector for the upper bound. -/
private theorem upper_norm_bound {n : ℕ} (v w : Fin (n + 1) → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    ‖lemmaSixMatrix v w‖ ≤ l2norm v * l2norm w + ∑ i, v i * w i := by
  let M := lemmaSixMatrix v w
  let B := vecMulVec v w + vecMulVec w v
  let μ := l2norm v * l2norm w + v ⬝ᵥ w
  let u := l2norm w • v + l2norm v • w
  have hμ : 0 < μ :=
    add_pos_of_pos_of_nonneg (mul_pos (l2norm_pos v hv) (l2norm_pos w hw))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (hw i).le)
  have hu (i : Fin (n + 1)) : 0 < u i :=
    add_pos (mul_pos (l2norm_pos w hw) (hv i)) (mul_pos (l2norm_pos v hv) (hw i))
  have hself (x : Fin (n + 1) → ℝ) : x ⬝ᵥ x = l2norm x ^ 2 := by
    rw [l2norm_sq]
    simp only [dotProduct, pow_two]
  have hBu : B *ᵥ u = μ • u := by
    dsimp only [B]
    rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
    funext i
    simp only [u, μ, dotProduct_add, dotProduct_smul, hself, dotProduct_comm w v,
      op_smul_eq_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hscaled : ‖μ⁻¹ • M‖ ≤ 1 := by
    apply l2_opNorm_le_one_of_eigenvalue_mem _
      ((lemmaSixMatrix_isHermitian v w).smul (by simp [IsSelfAdjoint]))
    apply abs_eigenvalue_le_of_pos_eigenvector (μ⁻¹ • M) (μ⁻¹ • B) u 1
    · intro i j
      exact mul_nonneg (inv_nonneg.mpr hμ.le) (lemmaSixMatrix_nonneg v w
        (fun k => (hv k).le) (fun k => (hw k).le) i j)
    · intro i j
      have hij : M i j ≤ B i j := by
        simpa [B, Matrix.vecMulVec_apply, mul_comm (v j) (w i)] using
          lemmaSixMatrix_le_add v w (fun k => (hv k).le) (fun k => (hw k).le) i j
      exact mul_le_mul_of_nonneg_left hij (inv_nonneg.mpr hμ.le)
    · exact hu
    · exact zero_lt_one
    · rw [Matrix.smul_mulVec, hBu, smul_smul, inv_mul_cancel₀ hμ.ne']
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ), inv_mul_le_iff₀ hμ,
    mul_one] at hscaled

/-- The Euclidean operator norm of the comparison matrix lies between the two bounds
used in the proof of Lemma 6 of [ChildsLee2008]. The singleton case is included. -/
theorem lemma_six_l2_opNorm_bounds {n : ℕ} (v w : Fin (n + 1) → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hratio : ∀ i : Fin n, w i.castSucc / w i.succ < v i.castSucc / v i.succ) :
    l2norm v * l2norm w ≤ ‖lemmaSixMatrix v w‖ ∧
      ‖lemmaSixMatrix v w‖ ≤ l2norm v * l2norm w + ∑ i, v i * w i :=
  ⟨lower_norm_bound v w hv hw hratio, upper_norm_bound v w hv hw⟩

end Qatlib.Papers.AdversarySrch07.MainResults.ComparisonNorm
