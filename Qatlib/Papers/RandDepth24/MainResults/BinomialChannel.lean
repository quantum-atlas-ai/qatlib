/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A binomial interpolation of repeated one-step channels

For the qDRIFT node in Eq. (16) of [RandDepth24], write the average
one-step channel as `1 + z • G z` at reciprocal depth `z`. The
binomial series uses polynomial coefficients that vanish above the
integer depth at every measured node. At step size zero it gives the
exponential of the first-order generator. This representation avoids
a choice of matrix logarithm.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.RandDepth24.MainResults

/-- The polynomial coefficient for the kth power of the divided
increment. At zero this is the kth exponential coefficient. -/
noncomputable def reciprocalBinomial (z : ℂ) (k : ℕ) : ℂ :=
  (∏ i ∈ Finset.range k, (1 - (i : ℂ) * z)) / (k.factorial : ℂ)

/-- For reciprocal integer steps, the coefficient equals the usual
binomial coefficient times the corresponding step power. -/
theorem reciprocal_binomial_on_grid (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    reciprocalBinomial ((n : ℂ)⁻¹) k = (n.choose k : ℂ) * ((n : ℂ)⁻¹)^k := by
  have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  unfold reciprocalBinomial
  calc
    _ = (∏ i ∈ Finset.range k, ((n - i : ℕ) : ℂ) * ((n : ℂ)⁻¹)) / (k.factorial : ℂ) := by
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hk), sub_mul, mul_inv_cancel₀ hnz]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
        Finset.prod_const, Finset.card_range, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      field_simp [hfac]

/-- At reciprocal integer steps, all terms strictly above the depth vanish. -/
theorem reciprocal_binomial_grid_tail (n k : ℕ) (hn : 0 < n) (hk : n < k) :
    reciprocalBinomial ((n : ℂ)⁻¹) k = 0 := by
  have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold reciprocalBinomial
  have h : (∏ i ∈ Finset.range k, (1 - (i : ℂ) * ((n : ℂ)⁻¹))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp [hnz])
  simp [h]

section Channel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The binomial extension evaluated at a step and a divided channel increment. -/
noncomputable def binomialChannel (z : ℂ) (G : A) : A :=
  ∑' k : ℕ, reciprocalBinomial z k • G^k

/-- The binomial extension at a positive reciprocal integer is exactly
the corresponding repeated one-step channel. This includes noncommuting
operator algebras because only one element and the identity are powered. -/
theorem binomial_channel_grid (n : ℕ) (hn : 0 < n) (G : A) :
    binomialChannel ((n : ℂ)⁻¹) G = (1 + ((n : ℂ)⁻¹) • G)^n := by
  unfold binomialChannel
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun k hk => by
    rw [reciprocal_binomial_grid_tail n k hn (by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk), zero_smul])]
  rw [add_comm 1, (Commute.one_right _).add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  rw [reciprocal_binomial_on_grid n k hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    one_pow, mul_one, smul_pow, mul_smul]
  rw [Algebra.smul_def (R := ℂ) (n.choose k : ℂ), map_natCast]
  exact (Nat.cast_commute (n.choose k) _).eq

/-- The zero-step value is the usual exponential of the generator. -/
theorem binomial_channel_zero (G : A) : binomialChannel 0 G = NormedSpace.exp G := by
  rw [binomialChannel, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  apply tsum_congr
  intro k
  simp [reciprocalBinomial, div_eq_mul_inv]

end Channel

end Qatlib.Papers.RandDepth24.MainResults
