/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RandDepth24.MainResults.BinomialChannel
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# Analyticity of the binomial channel near reciprocal step zero

The channel interpolation for [RandDepth24] has a summable scalar
majorant on a disk with bounded divided increments. The recurrence
for consecutive polynomial coefficients gives a direct uniform
convergence test. Thus holomorphy follows without a matrix logarithm.
-/

set_option autoImplicit false
set_option warningAsError true

open Filter Metric

namespace Qatlib.Papers.RandDepth24.MainResults

private noncomputable def channelMajorant (r M : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (M * (1 + (k : ℝ) * r) / ((k : ℝ) + 1)) * channelMajorant r M k

private theorem majorant_nonneg (r M : ℝ) (hr : 0 ≤ r) (hM : 0 ≤ M) (k : ℕ) :
    0 ≤ channelMajorant r M k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
    rw [channelMajorant]
    exact mul_nonneg (by positivity) ih

private theorem summable_majorant (r M : ℝ) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hsmall : M * r ≤ 1 / 4) : Summable (channelMajorant r M) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M)
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  have hfactor : M * (1 + (k : ℝ) * r) / ((k : ℝ) + 1) ≤ 1 / 2 := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [hN, hk', mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) k)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (majorant_nonneg r M hr hM _),
    abs_of_nonneg (majorant_nonneg r M hr hM _), channelMajorant]
  exact mul_le_mul_of_nonneg_right hfactor (majorant_nonneg r M hr hM k)

private theorem binomial_coeff_succ (z : ℂ) (k : ℕ) :
    reciprocalBinomial z (k + 1) =
      ((1 - (k : ℂ) * z) / ((k : ℂ) + 1)) * reciprocalBinomial z k := by
  simp only [reciprocalBinomial, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  generalize (∏ i ∈ Finset.range k, (1 - (i : ℂ) * z)) = P
  field_simp [hk, hf]

section Operators

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]

private theorem binomial_term_bound (z : ℂ) (X : A) (r M : ℝ)
    (hz : ‖z‖ ≤ r) (hX : ‖X‖ ≤ M) (k : ℕ) :
    ‖reciprocalBinomial z k • X^k‖ ≤ channelMajorant r M k := by
  have hr := (norm_nonneg z).trans hz
  have hM := (norm_nonneg X).trans hX
  induction k with
  | zero => simp [channelMajorant, reciprocalBinomial]
  | succ k ih =>
    have hc : ‖((1 - (k : ℂ) * z) / ((k : ℂ) + 1))‖ ≤
        (1 + (k : ℝ) * r) / ((k : ℝ) + 1) := by
      rw [norm_div, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ‖(1 : ℂ)‖ + ‖(k : ℂ) * z‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_one, norm_mul, Complex.norm_natCast]
          gcongr
    have hfactor : 0 ≤ (1 + (k : ℝ) * r) / ((k : ℝ) + 1) := by positivity
    rw [binomial_coeff_succ, pow_succ, mul_smul, ← smul_mul_assoc, norm_smul, channelMajorant]
    calc
      _ ≤ ‖((1 - (k : ℂ) * z) / ((k : ℂ) + 1))‖ *
          (‖reciprocalBinomial z k • X ^ k‖ * ‖X‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((1 + (k : ℝ) * r) / ((k : ℝ) + 1)) * (channelMajorant r M k * M) :=
        mul_le_mul hc (mul_le_mul ih hX (norm_nonneg _) (majorant_nonneg r M hr hM k))
          (by positivity) hfactor
      _ = _ := by ring

variable [CompleteSpace A]

omit [CompleteSpace A] in
/-- An explicit scalar series uniformly bounds the interpolated
channel on a disk where the divided increment norm is bounded. -/
theorem binomial_channel_disk_bound (G : ℂ → A) (r M : ℝ)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hsmall : M * r ≤ 1 / 4)
    (hG : ∀ z ∈ closedBall (0 : ℂ) r, ‖G z‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall (0 : ℂ) r, ‖binomialChannel z (G z)‖ ≤ C := by
  let u := channelMajorant r M
  have hs : Summable u := summable_majorant r M hr hM hsmall
  refine ⟨∑' k, u k, tsum_nonneg (majorant_nonneg r M hr hM), ?_⟩
  intro z hz
  have hz' : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
  have hd (k : ℕ) : ‖reciprocalBinomial z k • G z ^ k‖ ≤ u k :=
    binomial_term_bound z (G z) r M hz' (hG z hz) k
  have hnorm := Summable.of_nonneg_of_le (fun k : ℕ => norm_nonneg (reciprocalBinomial z k • G z ^ k)) hd hs
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hd hs)

/-- The same interpolation is analytic throughout such an open disk. -/
theorem binomial_channel_analytic (G : ℂ → A) (r M : ℝ)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hsmall : M * r ≤ 1 / 4)
    (hG : ∀ z ∈ ball (0 : ℂ) r, ‖G z‖ ≤ M)
    (hDiff : DifferentiableOn ℂ G (ball 0 r)) :
    AnalyticOnNhd ℂ (fun z => binomialChannel z (G z)) (ball 0 r) := by
  have hu := summable_majorant r M hr hM hsmall
  have hconv := tendstoUniformlyOn_tsum_nat
    (f := fun (k : ℕ) (z : ℂ) => reciprocalBinomial z k • G z ^ k) hu
    (s := ball (0 : ℂ) r) (fun k z hz => binomial_term_bound z (G z) r M
      (by simpa only [mem_ball, dist_zero_right] using (show dist z 0 < r from hz).le)
      (hG z hz) k)
  apply (hconv.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball).analyticOnNhd isOpen_ball
  apply Eventually.of_forall
  intro N
  apply DifferentiableOn.fun_sum
  intro k _
  change DifferentiableOn ℂ ((fun z => reciprocalBinomial z k) • G ^ k) (ball 0 r)
  apply DifferentiableOn.smul _ (hDiff.pow k)
  unfold reciprocalBinomial
  apply DifferentiableOn.div_const
  apply DifferentiableOn.fun_finsetProd
  intro i _
  fun_prop

end Operators

end Qatlib.Papers.RandDepth24.MainResults
