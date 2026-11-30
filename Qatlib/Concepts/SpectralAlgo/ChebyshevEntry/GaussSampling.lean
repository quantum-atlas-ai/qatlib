/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev series and Gauss samples

Finite first-kind Chebyshev series have a cosine representation and an orthogonal Gram matrix
for the arcsine weight. The Gauss grid inherits this Gram matrix below the aliasing threshold.
Uniform coefficient and sample errors are transferred with explicit constants.
-/

@[expose] public section

namespace Qatlib.Concepts.SpectralAlgo.ChebyshevEntry

open Polynomial Polynomial.Chebyshev MeasureTheory
open scoped BigOperators

/-- A finite Chebyshev expansion with modes from zero through `d - 1`. -/
noncomputable def chebyshevSeries (d : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range d, Polynomial.C (c j) * T ℝ (j : ℤ)

/-- Evaluating two steps of the first-kind recurrence requires only the two previous values. -/
theorem eval_chebyshev_succ_succ (j : ℕ) (x : ℝ) :
    (T ℝ ((j : ℤ) + 2)).eval x =
      2 * x * (T ℝ ((j : ℤ) + 1)).eval x - (T ℝ (j : ℤ)).eval x := by
  simp [T_add_two, mul_assoc]

/-- Substituting a cosine into a finite Chebyshev expansion gives its finite cosine series. -/
theorem chebyshev_series_eval_cos (d : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    (chebyshevSeries d c).eval (Real.cos θ) =
      ∑ j ∈ Finset.range d, c j * Real.cos (j * θ) := by
  simp only [chebyshevSeries, eval_finsetSum, eval_mul, eval_C, T_real_cos, Int.cast_natCast]

/-- Every real polynomial of degree less than `d` is a finite Chebyshev expansion. -/
theorem exists_chebyshev_series {p : ℝ[X]} {d : ℕ} (hp : p.degree < d) :
    ∃ c : ℕ → ℝ, chebyshevSeries d c = p := by
  have hmem : p ∈ degreeLT ℝ d := mem_degreeLT.mpr hp
  rw [← Sequence.span_degreeLT (chebyshevTSequence ℝ) (by simp),
    show Set.Iio d = (Finset.range d : Set ℕ) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  exact ⟨c, by simp [chebyshevSeries, chebyshevTSequence, smul_eq_C_mul]⟩

/-- A retained coefficient perturbation and a discarded finite tail contribute their respective
absolute coefficient masses to a uniform error on the full unit interval. -/
theorem chebyshev_series_truncation_error (d m : ℕ) (hd : d ≤ m) (c a : ℕ → ℝ) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(chebyshevSeries m c).eval x - (chebyshevSeries d a).eval x| ≤
        (∑ j ∈ Finset.range d, |c j - a j|) + ∑ j ∈ Finset.Ico d m, |c j| := by
  intro x hx
  have hb (j : ℕ) : |(T ℝ (j : ℤ)).eval x| ≤ 1 :=
    abs_eval_T_real_le_one _ (abs_le.mpr hx)
  simp only [chebyshevSeries, eval_finsetSum, eval_mul, eval_C]
  rw [← Finset.sum_range_add_sum_Ico _ hd]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  apply (abs_add_le _ _).trans
  apply add_le_add <;> apply (Finset.abs_sum_le_sum_abs _ _).trans <;> apply Finset.sum_le_sum
  · intro j _
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb j)
  · intro j _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb j)

/-- Node `j` of the `n`-point first-kind Gauss grid, in descending order for `j < n`. -/
noncomputable def gaussNode (n j : ℕ) : ℝ :=
  Real.cos ((2 * (j : ℝ) + 1) / (2 * (n : ℝ)) * Real.pi)

/-- All Gauss samples lie on the closed unit interval. -/
theorem gauss_node_mem_unit (n j : ℕ) : gaussNode n j ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Every node indexed below `n` is a root of the degree-`n` Chebyshev polynomial. -/
theorem eval_chebyshev_gauss_node {n j : ℕ} (hj : j < n) :
    (T ℝ (n : ℤ)).eval (gaussNode n j) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [gaussNode, T_real_cos, Int.cast_natCast]
  rw [show (n : ℝ) * ((2 * (j : ℝ) + 1) / (2 * (n : ℝ)) * Real.pi) =
      (j : ℝ) * Real.pi + Real.pi / 2 by field_simp]
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
  ring

/-- The unnormalized squared norm of mode `j` for the first-kind arcsine weight. -/
noncomputable def chebyshevMass (j : ℕ) : ℝ :=
  if j = 0 then Real.pi else Real.pi / 2

/-- The arcsine-weighted Gram matrix is diagonal, with a distinct mass for the constant mode. -/
theorem chebyshev_gram (j k : ℕ) :
    (∫ x, (T ℝ (j : ℤ)).eval x * (T ℝ (k : ℤ)).eval x ∂measureT) =
      if j = k then chebyshevMass j else 0 := by
  rcases eq_or_ne j k with rfl | hjk
  · rcases eq_or_ne j 0 with rfl | hj
    · simpa [chebyshevMass] using integral_eval_T_real_mul_self_measureT_zero
    · simpa [chebyshevMass, hj] using integral_T_real_mul_self_measureT_of_ne_zero hj
  · simpa [hjk] using integral_eval_T_real_mul_eval_T_real_measureT_of_ne hjk

/-- The Gauss rule applied to an arbitrary real-valued function, with total weight π for `n > 0`. -/
noncomputable def gaussSum (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (Real.pi / n) * ∑ j ∈ Finset.range n, f (gaussNode n j)

/-- Exact polynomial integration below degree `2 * n`, using the same node function as the
sample-error estimates. -/
theorem gauss_integral_eq {n : ℕ} {p : ℝ[X]} (hn : n ≠ 0) (hp : p.degree < 2 * n) :
    (∫ x, p.eval x ∂measureT) = gaussSum n p.eval :=
  integral_eq_sumZeroes hn hp

/-- The sample Gram matrix agrees with the continuous one when the sum of the two mode degrees
is below `2 * n`. -/
theorem gauss_gram {n j k : ℕ} (hn : n ≠ 0) (hjk : j + k < 2 * n) :
    gaussSum n (fun x => (T ℝ (j : ℤ)).eval x * (T ℝ (k : ℤ)).eval x) =
      if j = k then chebyshevMass j else 0 := by
  have hd : (T ℝ (j : ℤ) * T ℝ (k : ℤ)).degree < 2 * n := by
    rw [degree_mul, degree_T, degree_T]
    exact_mod_cast hjk
  simpa only [eval_mul] using (gauss_integral_eq hn hd).symm.trans
    (by simpa only [eval_mul] using chebyshev_gram j k)

/-- Node errors bounded by a single tolerance perturb the unnormalized Gauss rule by at most
π times that tolerance. If the reference samples come from a low-degree polynomial, this
also compares the perturbed rule with its exact weighted integral. -/
theorem gauss_integral_sample_error {n : ℕ} {p : ℝ[X]} (hn : n ≠ 0)
    (hp : p.degree < 2 * n) (samples : ℕ → ℝ) (ε : ℝ)
    (h : ∀ j < n, |samples j - p.eval (gaussNode n j)| ≤ ε) :
    |(Real.pi / n) * (∑ j ∈ Finset.range n, samples j) -
      (∫ x, p.eval x ∂measureT)| ≤ Real.pi * ε := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hw : 0 ≤ Real.pi / (n : ℝ) := by positivity
  rw [gauss_integral_eq hn hp, gaussSum, ← mul_sub, abs_mul, abs_of_nonneg hw,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ (Real.pi / n) * ∑ j ∈ Finset.range n, |samples j - p.eval (gaussNode n j)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw
    _ ≤ (Real.pi / n) * ∑ _j ∈ Finset.range n, ε :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)) hw
    _ = Real.pi * ε := by simp; field_simp

/-- If a continuous function has a uniformly accurate low-degree approximant, the errors in
integrating and sampling the residual are each at most π times the uniform tolerance. -/
theorem gauss_integral_error {n : ℕ} {p : ℝ[X]} (hn : n ≠ 0) (hp : p.degree < 2 * n)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (ε : ℝ)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - p.eval x| ≤ ε) :
    |gaussSum n f - (∫ x, f x ∂measureT)| ≤ 2 * Real.pi * ε := by
  have hs := gauss_integral_sample_error hn hp (fun j => f (gaussNode n j)) ε
    (fun j _ => h _ (gauss_node_mem_unit n j))
  have hi : |(∫ x, f x ∂measureT) - (∫ x, p.eval x ∂measureT)| ≤ Real.pi * ε := by
    rw [← MeasureTheory.integral_sub (integrable_measureT hf)
      (integrable_measureT (p.continuous.continuousOn)), integral_measureT_eq_integral_cos]
    have hcos (θ : ℝ) : ‖f (Real.cos θ) - p.eval (Real.cos θ)‖ ≤ ε :=
      h _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := Real.pi) (fun θ _ => hcos θ)
    simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_comm] using hb
  calc
    _ ≤ |gaussSum n f - (∫ x, p.eval x ∂measureT)| +
        |(∫ x, f x ∂measureT) - (∫ x, p.eval x ∂measureT)| := by
      rw [abs_sub_comm (∫ x, f x ∂measureT) (∫ x, p.eval x ∂measureT)]
      exact abs_sub_le _ _ _
    _ ≤ 2 * Real.pi * ε := by
      change |gaussSum n f - (∫ x, p.eval x ∂measureT)| ≤ Real.pi * ε at hs
      linarith

end Qatlib.Concepts.SpectralAlgo.ChebyshevEntry
