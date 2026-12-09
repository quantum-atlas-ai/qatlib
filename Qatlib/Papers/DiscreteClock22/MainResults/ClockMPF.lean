/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Multiproduct cancellation at the clock splitting nodes

[DiscreteClock22], Eq. (37) prescribes the moments of the weights used for
Richardson extrapolation in the inverse squares of the splitting counts.
Evaluating the Lagrange basis at zero constructs weights at arbitrary
distinct positive splitting counts.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {m : ℕ}

/-- The inverse-square node associated with one splitting count. -/
noncomputable def mpfNode (k : Fin m → ℕ) (i : Fin m) : ℝ := ((k i : ℝ) ^ 2)⁻¹

/-- The Vandermonde coefficient of the branch with splitting count `k i`. -/
noncomputable def mpfWeight (k : Fin m → ℕ) (i : Fin m) : ℝ :=
  Polynomial.eval 0 (Lagrange.basis Finset.univ (mpfNode k) i)

/-- The constant moment is one and every positive moment below order `m`
vanishes, giving the rows of [DiscreteClock22], Eq. (37). -/
theorem mpf_moment (k : Fin m → ℕ) (hk : Function.Injective k) (r : ℕ) (hr : r < m) :
    (∑ i, mpfWeight k i * mpfNode k i ^ r) = (0 : ℝ) ^ r := by
  have hinj : Function.Injective (mpfNode k) := by
    intro i j heq
    have hsq : (k i : ℝ) ^ 2 = (k j : ℝ) ^ 2 := inv_injective heq
    have hcast : (k i : ℝ) = (k j : ℝ) := by
      exact le_antisymm
        ((sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hsq.le)
        ((sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hsq.ge)
    exact hk (by exact_mod_cast hcast)
  have hdeg : (Polynomial.X ^ r : Polynomial ℝ).degree <
      (Finset.univ : Finset (Fin m)).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hr
  have h := congrArg (Polynomial.eval (0 : ℝ)) (Lagrange.eq_interpolate hinj.injOn hdeg)
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
  simpa only [mpfWeight, mul_comm] using h.symm

/-- Combining the branch expansions in Eq. (36) of [DiscreteClock22]
cancels each positive inverse-square error coefficient below order `m`.
This is the finite polynomial identity, leaving the analytic remainder separate. -/
theorem mpf_cancel {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (k : Fin m → ℕ) (hk : Function.Injective k) (hm : 0 < m) (coeff : ℕ → E) :
    (∑ i, mpfWeight k i • (∑ r ∈ Finset.range m, (mpfNode k i ^ r) • coeff r)) =
      coeff 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)]
  · rw [mpf_moment k hk 0 hm, pow_zero, one_smul]
  · intro r hr hr0
    rw [mpf_moment k hk r (Finset.mem_range.mp hr), zero_pow hr0, zero_smul]

end Qatlib.Papers.DiscreteClock22.MainResults
