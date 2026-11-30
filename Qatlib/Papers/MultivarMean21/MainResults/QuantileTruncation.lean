/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MultivarMean21.MainResults.SourceModel
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Quantile truncation for multivariate mean estimation

The proof of [CornelissenJerbi2021Mean], Theorem 3.4, centers the distribution, estimates
the mean on successive norm intervals, and discards the final tail. This module proves the
finite-distribution second-moment identity and the deterministic bounds used on a successful
run of that procedure. The Euclidean conversion gives the high-precision error implication in
[CornelissenJerbi2021Mean], Theorem 3.5. Quantile and shell estimation guarantees enter as
hypotheses. Success probabilities, oracle implementations, and query counts remain open here.

See [arXiv:2111.09787v2](https://arxiv.org/abs/2111.09787v2), pp. 12–13.
-/

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Papers.MultivarMean21.MainResults

namespace Qatlib.Papers.MultivarMean21.MainResults.QuantileTruncation

public section

/-- The second Euclidean moment of the random variable about the specified center. -/
@[expose] noncomputable def momentAbout {d : ℕ} (r : FinRV d) (center : Vec d) : ℝ :=
  ∑ ω, r.P ω * l2Err (r.X ω) center ^ 2

/-- The probability mass of the outcomes satisfying a predicate. -/
@[expose] noncomputable def eventMass {d : ℕ} (r : FinRV d) (event : r.Ω → Prop)
    [DecidablePred event] : ℝ :=
  ∑ ω ∈ Finset.univ.filter event, r.P ω

/-- The centered mean restricted to outcomes at Euclidean distance strictly greater than `a`. -/
@[expose] noncomputable def tailMean {d : ℕ} (r : FinRV d) (center : Vec d) (a : ℝ) : Vec d :=
  fun i => ∑ ω ∈ Finset.univ.filter (fun ω => a < l2Err (r.X ω) center),
    r.P ω * (r.X ω i - center i)

/-- The unnormalized centered mean on a norm interval `(a, b]`, expressed as a difference of
tail means. For ordered endpoints, only outcomes in that interval contribute. -/
@[expose] noncomputable def shellMean {d : ℕ} (r : FinRV d) (center : Vec d) (a b : ℝ) : Vec d :=
  fun i => tailMean r center a i - tailMean r center b i

/-- The centered second moment is the trace of the covariance matrix plus the squared
Euclidean error of the center. -/
theorem moment_about_eq_trace_add_sq {d : ℕ} (r : FinRV d) (center : Vec d) :
    momentAbout r center = Matrix.trace r.covMatrix + l2Err r.mean center ^ 2 := by
  simp only [momentAbout, l2Err, l2Nat, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Matrix.trace, Matrix.diag_apply, Finset.mul_sum, FinRV.covMatrix]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [show ∀ ω, r.P ω * (r.X ω i - center i) ^ 2 =
      r.P ω * (r.X ω i * r.X ω i) - 2 * center i * (r.P ω * r.X ω i) +
        center i ^ 2 * r.P ω from fun _ => by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, r.P_sum, FinRV.mean]
  ring

/-- A lower bound `p > 0` on the mass at or beyond a nonnegative radius bounds that
radius by the square root of the centered second moment divided by `p`. -/
theorem radius_le_sqrt_moment_div_mass {d : ℕ} (r : FinRV d) (center : Vec d)
    (a p : ℝ) (ha : 0 ≤ a) (hp : 0 < p)
    (hmass : p ≤ eventMass r (fun ω => a ≤ l2Err (r.X ω) center)) :
    a ≤ Real.sqrt (momentAbout r center / p) := by
  classical
  have hmoment : p * a ^ 2 ≤ momentAbout r center := calc
    _ ≤ eventMass r (fun ω => a ≤ l2Err (r.X ω) center) * a ^ 2 :=
      mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
    _ ≤ _ := by
      unfold eventMass momentAbout
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun ω hω => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
          mul_nonneg (r.P_nonneg ω) (sq_nonneg _))
      have hω' := (Finset.mem_filter.mp hω).2
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ ha (Real.sqrt_nonneg _)).2 hω') (r.P_nonneg ω)
  apply Real.le_sqrt_of_sq_le
  exact (le_div_iff₀ hp).2 (by simpa [mul_comm] using hmoment)

/-- Dividing a retained observation in a norm interval `(a, b]` by `b > 0` gives a
vector of norm at most one. Its expected norm, with zero output outside the interval,
is at most the mass strictly outside the inner radius. -/
theorem normalized_shell_expected_norm_le {d : ℕ} (r : FinRV d) (center : Vec d)
    (a b : ℝ) (hb : 0 < b) :
    (∑ ω ∈ Finset.univ.filter (fun ω =>
      a < l2Err (r.X ω) center ∧ l2Err (r.X ω) center ≤ b),
        r.P ω * (l2Err (r.X ω) center / b)) ≤
      eventMass r (fun ω => a < l2Err (r.X ω) center) := by
  classical
  unfold eventMass
  refine (Finset.sum_le_sum fun ω hω => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => r.P_nonneg ω)
  · have h := (Finset.mem_filter.mp hω).2.2
    simpa using mul_le_mul_of_nonneg_left ((div_le_one hb).2 h) (r.P_nonneg ω)
  · intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2.1⟩

/-- Each absolute coordinate difference is bounded by the Euclidean distance. -/
private theorem abs_coord_sub_le_l2Err {d : ℕ} (x y : Vec d) (i : Fin d) :
    |x i - y i| ≤ l2Err x y := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)

/-- Each coordinate of the discarded tail mean has absolute value at most the square
root of the product of the centered second moment and the discarded probability. -/
theorem abs_tail_mean_le {d : ℕ} (r : FinRV d) (center : Vec d) (a : ℝ) (i : Fin d) :
    |tailMean r center a i| ≤
      Real.sqrt (momentAbout r center * eventMass r (fun ω => a < l2Err (r.X ω) center)) := by
  classical
  let s := Finset.univ.filter (fun ω => a < l2Err (r.X ω) center)
  have hmoment : (∑ ω ∈ s, r.P ω * l2Err (r.X ω) center ^ 2) ≤ momentAbout r center :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
      mul_nonneg (r.P_nonneg ω) (sq_nonneg _)
  calc
    |tailMean r center a i| ≤ ∑ ω ∈ s, |r.P ω * (r.X ω i - center i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω ∈ s, r.P ω * l2Err (r.X ω) center := by
      simp only [abs_mul, abs_of_nonneg (r.P_nonneg _)]
      exact Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (abs_coord_sub_le_l2Err (r.X ω) center i) (r.P_nonneg ω)
    _ ≤ _ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt s
        (fun ω => Real.sqrt (r.P ω) * l2Err (r.X ω) center) (fun ω => Real.sqrt (r.P ω))
      simp only [mul_pow, Real.sq_sqrt (r.P_nonneg _)] at h
      have hmul (ω : r.Ω) : Real.sqrt (r.P ω) * l2Err (r.X ω) center *
          Real.sqrt (r.P ω) = r.P ω * l2Err (r.X ω) center := by
        rw [mul_right_comm, Real.mul_self_sqrt (r.P_nonneg ω)]
      simp only [hmul] at h
      rw [Real.sqrt_mul (show 0 ≤ momentAbout r center from
        Finset.sum_nonneg fun ω _ => mul_nonneg (r.P_nonneg ω) (sq_nonneg _))]
      exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmoment) (Real.sqrt_nonneg _))

/-- The estimates on successive norm intervals combine with the discarded tail bound.
Each interval's error is supplied after rescaling to the original units. The bound applies
coordinatewise to the estimate obtained by adding the center and summing all interval estimates. -/
theorem abs_recombined_mean_error_le {d : ℕ} (r : FinRV d) (center : Vec d) (k : ℕ)
    (a : ℕ → ℝ) (ha : a 0 = 0) (estimate : ℕ → Vec d) (error : ℕ → ℝ)
    (herror : ∀ j < k, ∀ i, |estimate j i - shellMean r center (a j) (a (j + 1)) i| ≤ error j)
    (i : Fin d) :
    |(center i + ∑ j ∈ Finset.range k, estimate j i) - r.mean i| ≤
      (∑ j ∈ Finset.range k, error j) +
        Real.sqrt (momentAbout r center * eventMass r (fun ω => a k < l2Err (r.X ω) center)) := by
  classical
  have hzero : tailMean r center 0 i = r.mean i - center i := by
    have hfull : (∑ ω, r.P ω * (r.X ω i - center i)) = r.mean i - center i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, r.P_sum, one_mul, FinRV.mean]
    rw [← hfull]
    unfold tailMean
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ω _ hω
    have hz : l2Err (r.X ω) center ≤ 0 := by simpa using hω
    have : r.X ω i - center i = 0 := abs_eq_zero.mp
      (le_antisymm ((abs_coord_sub_le_l2Err (r.X ω) center i).trans hz) (abs_nonneg _))
    rw [this, mul_zero]
  have htel : (∑ j ∈ Finset.range k, shellMean r center (a j) (a (j + 1)) i) =
      r.mean i - center i - tailMean r center (a k) i := by
    unfold shellMean
    rw [Finset.sum_range_sub' (fun j => tailMean r center (a j) i), ha, hzero]
  have heq : (center i + ∑ j ∈ Finset.range k, estimate j i) - r.mean i =
      (∑ j ∈ Finset.range k, (estimate j i - shellMean r center (a j) (a (j + 1)) i)) -
        tailMean r center (a k) i := by
    rw [Finset.sum_sub_distrib, htel]
    ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj => herror j (Finset.mem_range.mp hj) i))
    (abs_tail_mean_le r center (a k) i))

/-- A uniform error bound on all coordinates yields the high-precision Euclidean
error bound with dimension factor `√d`. The same constant works in every dimension. -/
theorem euclidean_error_le_of_coordinate_error {d : ℕ} (estimate mean : Vec d)
    (error : ℝ) (herror : 0 ≤ error) (h : ∀ i, |estimate i - mean i| ≤ error) :
    l2Err estimate mean ≤ Real.sqrt d * error := by
  rw [l2Err, l2Nat, ← Real.sqrt_sq herror, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d, error ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs (estimate i - mean i)]
      exact (sq_le_sq₀ (abs_nonneg _) herror).2 (h i)
    _ = _ := by simp [nsmul_eq_mul]

end

end Qatlib.Papers.MultivarMean21.MainResults.QuantileTruncation
