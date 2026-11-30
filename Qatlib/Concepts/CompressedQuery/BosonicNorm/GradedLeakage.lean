/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Leakage through nested occupation sectors

The Euclidean operator-norm recurrence in the proof of Lemma 13.8 of
[BostanciHaferkampNirkheZhandry2026](https://arxiv.org/pdf/2511.09551v2).
A finite basis has an integer grade, for example the number of odd nonzero momentum modes.
A uniform single-step tail estimate is propagated through a word of contractions. The
single-step estimates for the actual compressed oracle must be established separately.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Qatlib.Concepts.CompressedQuery.BosonicNorm

open scoped Matrix.Norms.L2Operator
open Finset

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Orthogonal projection onto the basis vectors of grade at most the cutoff. -/
def gradeProjector (grade : H → ℕ) (k : ℕ) : Matrix H H ℂ :=
  Matrix.diagonal fun x => if grade x ≤ k then 1 else 0

/-- Orthogonal projection onto the basis vectors strictly above the cutoff. -/
def gradeTail (grade : H → ℕ) (k : ℕ) : Matrix H H ℂ :=
  Matrix.diagonal fun x => if k < grade x then 1 else 0

/-- The low and high sectors partition the identity. -/
theorem gradeProjector_add_tail {J : Type*} [DecidableEq J] (grade : J → ℕ) (k : ℕ) :
    gradeProjector grade k + gradeTail grade k = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    by_cases hx : grade x ≤ k
    · simp [gradeProjector, gradeTail, hx, not_lt_of_ge hx]
    · simp [gradeProjector, gradeTail, hx, Nat.lt_of_not_ge hx]
  · simp [gradeProjector, gradeTail, Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]

/-- The Euclidean operator norm of the high-sector projection is at most one. -/
theorem gradeTail_norm_le (grade : H → ℕ) (k : ℕ) : ‖gradeTail grade k‖ ≤ 1 := by
  rw [gradeTail, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro x
  split <;> simp

/-- The Euclidean operator norm of the low-sector projection is at most one. -/
theorem gradeProjector_norm_le (grade : H → ℕ) (k : ℕ) : ‖gradeProjector grade k‖ ≤ 1 := by
  rw [gradeProjector, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro x
  split <;> simp

/-- Adding the shell above the preceding cutoff gives the next low-sector projection. -/
private theorem gradeProjector_succ (grade : H → ℕ) (k : ℕ) :
    gradeProjector grade (k + 1) = gradeProjector grade k +
      gradeProjector grade (k + 1) * gradeTail grade k := by
  unfold gradeProjector gradeTail
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  congr 1
  funext x
  by_cases h : grade x ≤ k
  · simp [h, Nat.le_succ_of_le h, not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]

/-- Chronological product with the first query acting on the right. -/
def queryProduct (A : ℕ → Matrix H H ℂ) : ℕ → Matrix H H ℂ
  | 0 => 1
  | m + 1 => A m * queryProduct A m

/-- The product of the first `m` query contractions is a contraction. -/
theorem queryProduct_norm_le (A : ℕ → Matrix H H ℂ) (hA : ∀ i, ‖A i‖ ≤ 1) (m : ℕ) :
    ‖queryProduct A m‖ ≤ 1 := by
  induction m with
  | zero =>
    have h : gradeProjector (fun _ : H => 0) 0 = 1 := by simp [gradeProjector]
    simpa only [queryProduct, h] using gradeProjector_norm_le (fun _ : H => 0) 0
  | succ m ih =>
    exact (norm_mul_le _ _).trans
      (by simpa only [one_mul] using mul_le_mul (hA m) ih (norm_nonneg _) zero_le_one)

/-- Pascal's identity sums the coefficients of all shells up to the cutoff. -/
private theorem sum_choose_shell (m k : ℕ) :
    (∑ j ∈ range (k + 1), (m + j).choose j) = (m + k + 1).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (m + k + 1).choose k + (m + k + 1).choose (k + 1) := by
        rw [sum_range_succ, ih, Nat.add_assoc]
      _ = _ := (Nat.choose_succ_succ' (m + k + 1) k).symm

/-- The one-step estimate in cutoff notation, with distance measured from the input sector. -/
private theorem cutoff_bound (grade : H → ℕ) (B : Matrix H H ℂ) (ε : ℝ)
    (hB : ∀ a b, ‖gradeTail grade (a + b) * B * gradeProjector grade a‖ ≤ ε ^ (b + 1))
    {j k : ℕ} (hjk : j ≤ k) :
    ‖gradeTail grade k * B * gradeProjector grade j‖ ≤ ε ^ (k - j + 1) := by
  simpa [Nat.add_sub_of_le hjk] using hB j (k - j)

/-- Bound the part of the next leakage fed by the low sectors of the current state.
The shell contribution uses the previous tail at exactly the preceding cutoff. -/
private theorem low_sector_contribution (grade : H → ℕ) (B M : Matrix H H ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (m k : ℕ) (hM : ‖M‖ ≤ 1)
    (hB : ∀ a b, ‖gradeTail grade (a + b) * B * gradeProjector grade a‖ ≤ ε ^ (b + 1))
    (hprev : ∀ j, ‖gradeTail grade j * M‖ ≤ ((m + j + 1).choose (j + 1) : ℝ) * ε ^ (j + 1)) :
    ‖gradeTail grade k * B * gradeProjector grade k * M‖ ≤
      ((m + k + 1).choose k : ℝ) * ε ^ (k + 1) := by
  have hprefix : ∀ j ≤ k, ‖gradeTail grade k * B * gradeProjector grade j * M‖ ≤
      (∑ s ∈ range (j + 1), ((m + s).choose s : ℝ)) * ε ^ (k + 1) := by
    intro j hj
    induction j with
    | zero =>
      simpa using (norm_mul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hM |>.trans (cutoff_bound grade B ε hB hj))
    | succ j ih =>
      have hs : ‖gradeTail grade k * B * (gradeProjector grade (j + 1) * gradeTail grade j) * M‖ ≤
          ((m + (j + 1)).choose (j + 1) : ℝ) * ε ^ (k + 1) := by
        simp only [Matrix.mul_assoc]
        calc
          _ ≤ ‖gradeTail grade k * B * gradeProjector grade (j + 1)‖ * ‖gradeTail grade j * M‖ :=
            by simpa only [Matrix.mul_assoc] using
              (norm_mul_le (gradeTail grade k * B * gradeProjector grade (j + 1)) (gradeTail grade j * M))
          _ ≤ ε ^ (k - (j + 1) + 1) * (((m + j + 1).choose (j + 1) : ℝ) * ε ^ (j + 1)) :=
            mul_le_mul (cutoff_bound grade B ε hB hj) (hprev j) (norm_nonneg _) (by positivity)
          _ = ((m + (j + 1)).choose (j + 1) : ℝ) * ε ^ (k + 1) := by
            rw [mul_left_comm, ← pow_add, show k - (j + 1) + 1 + (j + 1) = k + 1 by omega]
            simp only [Nat.add_assoc]
      rw [gradeProjector_succ grade j, mul_add, add_mul, sum_range_succ, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (ih (by omega)) hs)
  simpa only [← Nat.cast_sum, sum_choose_shell] using hprefix k le_rfl

/-- After `m + 1` queries a state initially in grade zero leaks above grade `k` with
operator norm at most `(m+k+1).choose (k+1) * ε^(k+1)`. The same `ε` controls every
single-query block and the conclusion is uniform over all input vectors. -/
theorem queryProduct_tail_norm_le (grade : H → ℕ) (A : ℕ → Matrix H H ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hA : ∀ i, ‖A i‖ ≤ 1)
    (hstep : ∀ i a b, ‖gradeTail grade (a + b) * A i * gradeProjector grade a‖ ≤ ε ^ (b + 1))
    (m k : ℕ) :
    ‖gradeTail grade k * queryProduct A (m + 1) * gradeProjector grade 0‖ ≤
      ((m + k + 1).choose (k + 1) : ℝ) * ε ^ (k + 1) := by
  induction m generalizing k with
  | zero => simpa [queryProduct] using hstep 0 0 k
  | succ m ih =>
    let M := queryProduct A (m + 1) * gradeProjector grade 0
    have hM : ‖M‖ ≤ 1 := (norm_mul_le _ _).trans
      (by
        simpa only [one_mul] using
          mul_le_mul (queryProduct_norm_le A hA (m + 1)) (gradeProjector_norm_le grade 0)
            (norm_nonneg _) zero_le_one)
    calc
      _ = ‖gradeTail grade k * A (m + 1) * M‖ := by simp [queryProduct, M, Matrix.mul_assoc]
      _ = ‖gradeTail grade k * A (m + 1) * gradeProjector grade k * M +
          gradeTail grade k * A (m + 1) * gradeTail grade k * M‖ := by
        rw [← add_mul, ← mul_add, gradeProjector_add_tail, mul_one]
      _ ≤ ((m + k + 1).choose k : ℝ) * ε ^ (k + 1) +
          ((m + k + 1).choose (k + 1) : ℝ) * ε ^ (k + 1) := by
        refine (norm_add_le _ _).trans (add_le_add
          (low_sector_contribution grade _ M ε hε m k hM (hstep (m + 1)) (by
            intro j
            simpa only [M, Matrix.mul_assoc] using ih j)) ?_)
        rw [Matrix.mul_assoc (gradeTail grade k * A (m + 1))]
        refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_)
        · exact (norm_mul_le _ _).trans (by
            simpa only [one_mul] using
              mul_le_mul (gradeTail_norm_le grade k) (hA (m + 1)) (norm_nonneg _) zero_le_one)
        · simpa only [M, Matrix.mul_assoc] using ih k
      _ = _ := by
        rw [← add_mul, ← Nat.cast_add, ← Nat.choose_succ_succ, Nat.add_right_comm m k 1]

/-- A contractive readout bounded by `K` on the low sector has a uniform final amplitude
bound after the query word. This propagates an operator estimate on the readout, rather
than requiring a success probability estimate for the final state. -/
theorem queryProduct_readout_norm_le (grade : H → ℕ) (A : ℕ → Matrix H H ℂ)
    (D : Matrix H H ℂ) (ε K : ℝ) (hε : 0 ≤ ε) (hA : ∀ i, ‖A i‖ ≤ 1)
    (hstep : ∀ i a b, ‖gradeTail grade (a + b) * A i * gradeProjector grade a‖ ≤ ε ^ (b + 1))
    (m k : ℕ) (hD : ‖D‖ ≤ 1) (hreadout : ‖D * gradeProjector grade k‖ ≤ K) :
    ‖D * queryProduct A (m + 1) * gradeProjector grade 0‖ ≤
      K + ((m + k + 1).choose (k + 1) : ℝ) * ε ^ (k + 1) := by
  let M := queryProduct A (m + 1) * gradeProjector grade 0
  have hM : ‖M‖ ≤ 1 := (norm_mul_le _ _).trans
    (by
      simpa only [one_mul] using
        mul_le_mul (queryProduct_norm_le A hA (m + 1)) (gradeProjector_norm_le grade 0)
          (norm_nonneg _) zero_le_one)
  rw [Matrix.mul_assoc]
  change ‖D * M‖ ≤ _
  have hsplit : D * M = (D * gradeProjector grade k) * M + D * (gradeTail grade k * M) := by
    calc
      _ = D * (gradeProjector grade k + gradeTail grade k) * M := by
        rw [gradeProjector_add_tail, mul_one]
      _ = _ := by rw [mul_add, add_mul, Matrix.mul_assoc D (gradeTail grade k) M]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hM).trans hreadout))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hD).trans
      (by simpa only [M, Matrix.mul_assoc] using queryProduct_tail_norm_le grade A ε hε hA hstep m k))))

end Qatlib.Concepts.CompressedQuery.BosonicNorm
