/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Linarith

/-!
# Rounding an approximate eigenvector to signs

The reduction in [ChenGilyenDeWolf2024], §5.1, rounds an approximation to a
constant-magnitude sign vector entrywise. Here a sign mismatch costs at least
the square of that magnitude in Euclidean error. This is the deterministic
rounding step common to Corollaries 5.2 and 5.4, with the target orientation
fixed beforehand.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.QTopEigenvec24.MainResults.SignRounding

/-- Round a real coordinate to its sign bit, sending zero to the nonnegative side. -/
noncomputable def roundSign (x : ℝ) : Bool := decide (0 ≤ x)

/-- If the target has magnitude `a > 0` in every coordinate, the number of
coordinates rounded incorrectly is controlled by squared Euclidean error.
Each mismatch contributes at least `a²` to that error. -/
theorem hamming_rounding_le_sq_norm {ι : Type*} [Fintype ι]
    (u : ι → Bool) (w : EuclideanSpace ℝ ι) {a : ℝ} (ha : 0 < a) :
    (hammingDist u (fun i => roundSign (w i)) : ℝ) * a ^ 2 ≤
      ‖w - (WithLp.toLp 2 fun i => if u i then a else -a : EuclideanSpace ℝ ι)‖ ^ 2 := by
  have hsum : (hammingDist u (fun i => roundSign (w i)) : ℝ) * a ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i => u i ≠ roundSign (w i)), a ^ 2 := by
    simp [hammingDist, nsmul_eq_mul]
  rw [EuclideanSpace.real_norm_sq_eq, hsum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  change (if u i ≠ roundSign (w i) then a ^ 2 else 0) ≤
    (w i - (if u i then a else -a)) ^ 2
  split
  · rename_i h
    cases hs : u i with
    | false =>
      have hw : 0 ≤ w i := by
        by_contra hn
        exact h (by simp [hs, roundSign, hn])
      simp
      exact (sq_le_sq₀ ha.le (by linarith)).2 (by linarith)
    | true =>
      have hw : w i < 0 := by
        by_contra hn
        exact h (by simp [hs, roundSign, le_of_not_gt hn])
      simp
      nlinarith only [sq_nonneg (w i), mul_nonpos_of_nonneg_of_nonpos ha.le hw.le]
  · exact sq_nonneg _

end Qatlib.Papers.QTopEigenvec24.MainResults.SignRounding
