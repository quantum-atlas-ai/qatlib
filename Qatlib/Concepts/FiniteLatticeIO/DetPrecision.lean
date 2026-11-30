/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entry precision for a lattice determinant

Changing a product can be bounded by replacing its factors one at a time.
Each signed Leibniz term has the same bound, and there are factorially many
terms. Thus a coordinate enclosure gives an explicit sufficient precision
for the absolute determinant of a log-lattice basis.
-/

@[expose] public section

namespace Qatlib.Concepts.FiniteLatticeIO.DetPrecision

open scoped BigOperators

/-- The error of a product under component errors at most `eps` and
absolute component bounds at most `B`, for `B ≥ 1`. -/
theorem product_error {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (B eps : ℝ) (hB : 1 ≤ B) (heps : 0 ≤ eps)
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i| ≤ B) (he : ∀ i, |f i - g i| ≤ eps) :
    |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ (s.card : ℝ) * eps * B ^ s.card := by
  classical
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hprod : |∏ j ∈ s, f j| ≤ B ^ s.card := by
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hf j)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one]
    calc
      _ = |(f i - g i) * (∏ j ∈ s, f j) +
          g i * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j))| := by congr 1; ring
      _ ≤ |(f i - g i) * (∏ j ∈ s, f j)| +
          |g i * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j))| := abs_add_le _ _
      _ ≤ eps * B ^ s.card + B * ((s.card : ℝ) * eps * B ^ s.card) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (he i) hprod (abs_nonneg _) heps)
          (mul_le_mul (hg i) ih (abs_nonneg _) hB₀)
      _ ≤ eps * B ^ (s.card + 1) + B * ((s.card : ℝ) * eps * B ^ s.card) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ heps) le_rfl
        simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hB (pow_nonneg hB₀ _)
      _ = _ := by rw [pow_succ]; ring

/-- A common upper bound on the perturbation of the absolute determinant of
two matrices whose entries have absolute value at most `B ≥ 1`. -/
theorem abs_det_error {r : ℕ} (A A' : Matrix (Fin r) (Fin r) ℝ) (B eps : ℝ)
    (hB : 1 ≤ B) (heps : 0 ≤ eps)
    (ha : ∀ i j, |A i j| ≤ B) (ha' : ∀ i j, |A' i j| ≤ B)
    (he : ∀ i j, |A i j - A' i j| ≤ eps) :
    abs (|A.det| - |A'.det|) ≤ (r.factorial : ℝ) * (r : ℝ) * eps * B ^ r := by
  classical
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin r), (r : ℝ) * eps * B ^ r := by
      apply Finset.sum_le_sum
      intro σ _
      rw [← mul_sub, abs_mul, abs_unit_intCast, one_mul]
      simpa using product_error Finset.univ (fun j => A (σ j) j) (fun j => A' (σ j) j)
        B eps hB heps (fun j => ha (σ j) j) (fun j => ha' (σ j) j)
        (fun j => he (σ j) j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The sufficient dyadic entry error for a target determinant error. -/
theorem dyadic_det_precision {r p : ℕ} (A A' : Matrix (Fin r) (Fin r) ℝ) (B tol : ℝ)
    (hB : 1 ≤ B) (ha : ∀ i j, |A i j| ≤ B) (ha' : ∀ i j, |A' i j| ≤ B)
    (he : ∀ i j, |A i j - A' i j| ≤ 1 / (2 : ℝ) ^ p)
    (hprec : (r.factorial : ℝ) * (r : ℝ) * B ^ r ≤ tol * (2 : ℝ) ^ p) :
    abs (|A.det| - |A'.det|) ≤ tol := by
  apply (abs_det_error A A' B (1 / (2 : ℝ) ^ p) hB (by positivity) ha ha' he).trans
  rw [show (r.factorial : ℝ) * (r : ℝ) * (1 / (2 : ℝ) ^ p) * B ^ r =
    ((r.factorial : ℝ) * (r : ℝ) * B ^ r) / (2 : ℝ) ^ p by ring]
  exact (div_le_iff₀ (by positivity)).2 hprec

end Qatlib.Concepts.FiniteLatticeIO.DetPrecision
