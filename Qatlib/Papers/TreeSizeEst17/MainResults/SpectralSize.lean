/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral size bounds with an auxiliary root edge

The estimates in [AmbainisKokainis2017], Lemma 15, compare a symmetric matrix from the
tree-size walk to a positive rank-one matrix. The root weight includes the contribution
of the auxiliary edge, and the root row and column use the exact bound of Lemma 14.
The norm is the operator norm on real Euclidean space. The inputs are the entrywise
bounds of Lemma 14. Deriving those inputs from the walk and identifying the norm with
the inverse squared half-phase require separate arguments.
-/

@[expose] public section

namespace Qatlib.Papers.TreeSizeEst17.MainResults

open Matrix WithLp
open scoped RealInnerProductSpace

variable {V : Type*} [DecidableEq V]

/-- The square root of the degree, with the squared auxiliary-edge coefficient
added only at the root. -/
noncomputable def augmentedDegreeWeight (d : V → ℝ) (root : V) (α : ℝ) (i : V) : ℝ :=
  Real.sqrt (d i + if i = root then (α ^ 2)⁻¹ else 0)

/-- The entrywise comparison of Lemma 15 follows from Lemma 14 with the actual root
weight. Integral positive degrees and positive depth are used through `1 ≤ d i` and `1 ≤ n`. -/
theorem degree_entry_bounds
    (K : Matrix V V ℝ) (d : V → ℝ) (root : V) {α n : ℝ}
    (hα : α ≠ 0) (hn : 1 ≤ n) (hd : ∀ i, 1 ≤ d i)
    (hlo : ∀ i j, α ^ 2 * augmentedDegreeWeight d root α i *
      augmentedDegreeWeight d root α j ≤ K i j)
    (hhi : ∀ i j, K i j ≤ (α ^ 2 + n) * augmentedDegreeWeight d root α i *
      augmentedDegreeWeight d root α j)
    (hroot : ∀ i j, i = root ∨ j = root → K i j =
      α ^ 2 * augmentedDegreeWeight d root α i * augmentedDegreeWeight d root α j) :
    ∀ i j, α ^ 2 * Real.sqrt (d i) * Real.sqrt (d j) ≤ K i j ∧
      K i j ≤ (α ^ 2 + n) * Real.sqrt (d i) * Real.sqrt (d j) := by
  let a := augmentedDegreeWeight d root α
  have ha (i : V) : 0 ≤ a i := Real.sqrt_nonneg _
  have hinv : 0 ≤ (α ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg α)
  have hl (i : V) : Real.sqrt (d i) ≤ a i := by
    apply Real.sqrt_le_sqrt
    -- The extra squared amplitude only increases the root weight.
    split <;> linarith
  have hc : 0 ≤ 1 + (α ^ 2)⁻¹ := by positivity
  have hu (i : V) : a i ≤ Real.sqrt (1 + (α ^ 2)⁻¹) * Real.sqrt (d i) := by
    rw [← Real.sqrt_mul hc]
    apply Real.sqrt_le_sqrt
    have hmul := mul_le_mul_of_nonneg_left (hd i) hinv
    change d i + (if i = root then (α ^ 2)⁻¹ else 0) ≤ (1 + (α ^ 2)⁻¹) * d i
    split <;> nlinarith
  intro i j
  constructor
  · calc
      α ^ 2 * Real.sqrt (d i) * Real.sqrt (d j) ≤ α ^ 2 * a i * a j :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hl i) (sq_nonneg α)) (hl j)
          (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg α) (ha i))
      _ ≤ K i j := hlo i j
  · by_cases h : i = root ∨ j = root
    · rw [hroot i j h]
      let c := Real.sqrt (1 + (α ^ 2)⁻¹)
      calc
        α ^ 2 * a i * a j ≤ α ^ 2 * (c * Real.sqrt (d i)) * (c * Real.sqrt (d j)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hu i) (sq_nonneg α)) (hu j)
            (ha j) (by dsimp [c]; positivity)
        _ = (α ^ 2 + 1) * Real.sqrt (d i) * Real.sqrt (d j) := by
          have heq : α ^ 2 * c ^ 2 = α ^ 2 + 1 := by
            rw [Real.sq_sqrt hc]
            field_simp [hα]
          linear_combination (Real.sqrt (d i) * Real.sqrt (d j)) * heq
        _ ≤ _ := by gcongr
    · obtain ⟨hi, hj⟩ := not_or.mp h
      simpa [augmentedDegreeWeight, hi, hj] using hhi i j

variable [Fintype V]

/-- Entrywise comparison with nonnegative rank-one matrices bounds the Euclidean
operator norm of a symmetric matrix. The mass `∑ i, u i ^ 2` is the squared Euclidean
norm of the comparison vector. -/
theorem spectral_norm_bounds_of_rank_one_comparison
    (K : Matrix V V ℝ) (hK : K.IsHermitian) (u : V → ℝ) (hu : ∀ i, 0 ≤ u i)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hl : ∀ i j, lo * u i * u j ≤ K i j)
    (hh : ∀ i j, K i j ≤ hi * u i * u j) :
    lo * (∑ i, u i ^ 2) ≤ ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) K‖ ∧
      ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) K‖ ≤ hi * (∑ i, u i ^ 2) := by
  let L := Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) K
  have hL : L.IsSymmetric := by
    simpa only [L, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hK
  have hQ (x : EuclideanSpace ℝ V) :
      L.reApplyInnerSelf x = ∑ i, ∑ j, K i j * x i * x j := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, real_inner_comm, Matrix.inner_toEuclideanCLM]
    simp only [RCLike.re_to_real, dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hfactor (c : ℝ) (x : V → ℝ) :
      (∑ i, ∑ j, c * x i * x j) = c * (∑ i, x i) ^ 2 := by
    calc
      (∑ i, ∑ j, c * x i * x j) = ∑ i, (c * x i) * (∑ j, x j) := by
        simp only [Finset.mul_sum]
      _ = c * (∑ i, x i) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
  constructor
  · let x : EuclideanSpace ℝ V := toLp 2 u
    by_cases hx : x = 0
    · have hu0 (i : V) : u i = 0 := congrArg (fun z : EuclideanSpace ℝ V => z i) hx
      simp [hu0]
    · have hxpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
      have hlower : lo * (∑ i, u i ^ 2) ^ 2 ≤ L.reApplyInnerSelf x := by
        rw [hQ, ← hfactor]
        apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc
          lo * u i ^ 2 * u j ^ 2 = (lo * u i * u j) * u i * u j := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hl i j) (hu i)) (hu j)
      have hnorm : ‖x‖ ^ 2 = ∑ i, u i ^ 2 := EuclideanSpace.real_norm_sq_eq x
      calc
        lo * (∑ i, u i ^ 2) ≤ L.rayleighQuotient x := by
          apply (le_div_iff₀ hxpos).mpr
          rw [hnorm, mul_assoc, ← pow_two]
          exact hlower
        _ ≤ |L.rayleighQuotient x| := le_abs_self _
        _ ≤ ‖L‖ := L.rayleighQuotient_le_norm x
  · rw [L.norm_eq_iSup_rayleighQuotient hL]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · rw [hx, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      exact mul_nonneg hhi (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
    rw [abs_div, abs_sq, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2), hQ]
    have hn (i j : V) : 0 ≤ K i j :=
      (mul_nonneg (mul_nonneg hlo (hu i)) (hu j)).trans (hl i j)
    calc
      |∑ i, ∑ j, K i j * x i * x j| ≤ ∑ i, ∑ j, hi * (u i * |x i|) * (u j * |x j|) := by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hn i j)]
        calc
          K i j * |x i| * |x j| ≤ (hi * u i * u j) * |x i| * |x j| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hh i j) (abs_nonneg _)) (abs_nonneg _)
          _ = _ := by ring
      _ = hi * (∑ i, u i * |x i|) ^ 2 := hfactor _ _
      _ ≤ (hi * ∑ i, u i ^ 2) * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hhi
        simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => |x i|)

/-- The Euclidean spectral size lies between `α²` and `α² + n` times the sum of the
ordinary degrees. In the paper each ordinary edge contributes to exactly one degree
on this side of the bipartition. -/
theorem spectral_size_bounds
    (K : Matrix V V ℝ) (hK : K.IsHermitian) (d : V → ℝ) (root : V) {α n : ℝ}
    (hα : α ≠ 0) (hn : 1 ≤ n) (hd : ∀ i, 1 ≤ d i)
    (hlo : ∀ i j, α ^ 2 * augmentedDegreeWeight d root α i *
      augmentedDegreeWeight d root α j ≤ K i j)
    (hhi : ∀ i j, K i j ≤ (α ^ 2 + n) * augmentedDegreeWeight d root α i *
      augmentedDegreeWeight d root α j)
    (hroot : ∀ i j, i = root ∨ j = root → K i j =
      α ^ 2 * augmentedDegreeWeight d root α i * augmentedDegreeWeight d root α j) :
    α ^ 2 * (∑ i, d i) ≤ ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) K‖ ∧
      ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) K‖ ≤ (α ^ 2 + n) * (∑ i, d i) := by
  have hb := degree_entry_bounds K d root hα hn hd hlo hhi hroot
  have hw (i : V) : Real.sqrt (d i) ^ 2 = d i := Real.sq_sqrt (zero_le_one.trans (hd i))
  simpa only [hw] using
    spectral_norm_bounds_of_rank_one_comparison K hK (fun i => Real.sqrt (d i))
      (fun _ => Real.sqrt_nonneg _) (sq_nonneg α) (add_nonneg (sq_nonneg α) (zero_le_one.trans hn))
      (fun i j => (hb i j).1) (fun i j => (hb i j).2)

end Qatlib.Papers.TreeSizeEst17.MainResults
