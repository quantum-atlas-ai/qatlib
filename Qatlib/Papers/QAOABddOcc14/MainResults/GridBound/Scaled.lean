/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Extremum
public import Qatlib.Papers.QAOABddOcc14.MainResults.Expansion.Aggregate
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Apply the cosine grid to the Taylor polynomial of the measured score
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Polynomial Polynomial.Chebyshev

variable {k : ℕ} {P : ℝ[X]}

open Expansion
variable {n : ℕ} (A : E3Instance n)

/-- Evaluate the input-dependent approximation at scale r. The higher part
contains only the powers identified by the original coefficient sums. -/
def scaled (k : ℕ) (r : ℝ) : ℝ[X] :=
  monomial 1 (A.numEquations / (2:ℝ) * r) +
    ∑ j ∈ Finset.range (k+1), monomial j (aggCoeff A (higher A k) j * r^j)

/-- The rescaled approximation has degree at most k. -/
theorem degree (hk : 0 < k) (r : ℝ) : (scaled A k r).natDegree ≤ k := by
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_monomial_le _).trans hk) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.mp hi)

/-- Rescaling introduces no new constant term and scales the physical
linear coefficient by r. -/
theorem low (k : ℕ) (r : ℝ) (j : ℕ) (hj : j < 3) :
    (scaled A k r).coeff j =
      if 1 = j then A.numEquations / (2:ℝ) * r else 0 := by
  rw [scaled,coeff_add,coeff_monomial,finsetSum_coeff]
  apply add_eq_left.mpr
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial]
  split
  next e =>
    have he : aggCoeff A (higher A k) i = 0 := by
      by_contra h
      have := (supported A k i h).2.1
      omega
    rw [he,zero_mul]
  next => rfl

/-- The univariate evaluation is exactly the model for angle rx. -/
theorem scaled_eval (k : ℕ) (r x : ℝ) :
    (scaled A k r).eval x = model A k (r*x) := by
  rw [scaled,eval_add,eval_monomial,pow_one,eval_finsetSum,model,high_sum,mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial,mul_pow,mul_assoc]

/-- Equation (41) at any given nonnegative scale r, witnessed by a
specific index among the k+1 nodes. -/
theorem best_node (hk : Odd k) {r : ℝ} (hr : 0 ≤ r) :
    ∃ i ≤ k, A.numEquations / (2:ℝ) * r ≤ k * |model A k (r * node k i)| := by
  have hk' : 0 < k := by obtain ⟨m,rfl⟩ := hk;omega
  have hz : (scaled A k r).coeff 0 = 0 := by rw [low A k r _ (by decide)];simp
  obtain ⟨i,hi,h⟩ := extremum hk (degree A hk' r) hz
  rw [low A k r 1 (by decide),ite_eq_left rfl,abs_of_nonneg (by positivity),scaled_eval] at h
  exact ⟨i,hi,h⟩

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
