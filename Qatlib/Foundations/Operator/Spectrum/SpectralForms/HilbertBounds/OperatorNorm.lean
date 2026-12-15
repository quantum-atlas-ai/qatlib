/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Spectrum.SpectralForms.HilbertBounds.Bilinear
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-!
# The operator norm of a truncated Hilbert matrix

If the entries of a complex matrix are bounded in modulus by the Hilbert entries, its action
on finite Euclidean space has operator norm at most π. Testing against coordinatewise moduli
reduces the complex estimate to the real Hilbert bilinear bound.
-/

noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace Qatlib.Foundations.SpectralForms.HilbertBounds

/-- Complex matrices dominated in modulus by the Hilbert kernel have Euclidean operator norm
at most π in every finite dimension. -/
theorem opNorm_le_pi_of_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ hilbEntry i.val j.val) : ‖A‖ ≤ Real.pi := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le Real.pi_pos.le
  intro x y hx hy
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have hrow (i : Fin n) : ‖(T x) i‖ ≤ ∑ j, hilbEntry i.val j.val * ‖x j‖ := by
    change ‖∑ j, A i j * x j‖ ≤ _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
  have hbil := hilbert_bilinear_norm n (fun i => ‖y i‖) (fun j => ‖x j‖)
  rw [← EuclideanSpace.norm_eq y, ← EuclideanSpace.norm_eq x, hy, hx, mul_one, mul_one] at hbil
  change (∑ i, y i * star ((T x) i)).re ≤ Real.pi
  calc
    _ ≤ ‖∑ i, y i * star ((T x) i)‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖y i * star ((T x) i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖y i‖ * hilbEntry i.val j.val * ‖x j‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_star]
      simpa only [Finset.mul_sum, mul_assoc] using
        mul_le_mul_of_nonneg_left (hrow i) (norm_nonneg (y i))
    _ ≤ _ := (le_abs_self _).trans hbil

/-- The finite complex Hilbert matrix trimmed to its first `n` anti-diagonals. -/
def truncatedHilbert (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i.val + j.val < n then (hilbEntry i.val j.val : ℂ) else 0

/-- The anti-diagonal truncation has complex ℓ² operator norm at most π. -/
theorem truncated_norm_le_pi (n : ℕ) : ‖truncatedHilbert n‖ ≤ Real.pi := by
  apply opNorm_le_pi_of_entry_bound
  intro i j
  by_cases h : i.val + j.val < n
  · simp [truncatedHilbert, h, abs_of_pos (hilbEntry_pos i.val j.val)]
  · simpa [truncatedHilbert, h] using (hilbEntry_pos i.val j.val).le

end Qatlib.Foundations.SpectralForms.HilbertBounds
