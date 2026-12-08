/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Qatlib.Papers.NonlinearDE20.ErrorAnalysis.TaylorDegree

/-!
# Taylor approximation of the normalization factor

[LloydEtAl2020], supplementary material, Eq. (S5), uses the factor
`(1 - y) ^ (-1 / 2)`, where `y` is the squared norm of the lifted state and is at most
one half. The central-binomial Taylor polynomial has a uniform remainder on that interval,
and the real part of the complex inner product gives the derivative bracket. A uniform
bound on the trajectory velocity then gives a logarithmic Taylor degree for the full
normalization-coordinate derivative along that trajectory and for the coordinate obtained
by integrating it from the exact initial value on a finite interval.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace Qatlib.Papers.NonlinearDE20.ErrorAnalysis

/-- The first `terms` Taylor terms of the normalization factor in [LloydEtAl2020],
supplementary Eq. (S5). -/
noncomputable def normalizationTaylor (terms : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range terms, (Nat.centralBinom k : ℝ) * (y / 4) ^ k

/-- The alternating generalized binomial coefficient of exponent negative one half
is the central binomial coefficient divided by a power of four. -/
private theorem signed_half_choose (k : ℕ) :
    (-1 : ℝ) ^ k * Ring.choose (-(1 / 2) : ℝ) k = (Nat.centralBinom k : ℝ) / 4 ^ k := by
  induction k with
  | zero => norm_num [Nat.centralBinom]
  | succ k ih =>
    have hchoose := Ring.choose_smul_choose (-(1 / 2) : ℝ) (n := k + 1) (k := k) (Nat.le_succ k)
    rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_succ,
      show k + 1 - k = 1 by omega, Ring.choose_one_right] at hchoose
    have hcentral : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    apply (mul_right_inj' (show (k : ℝ) + 1 ≠ 0 by positivity)).mp
    calc
      _ = -((-1 : ℝ) ^ k * (((k : ℝ) + 1) * Ring.choose (-(1 / 2) : ℝ) (k + 1))) := by
        rw [pow_succ]
        ring
      _ = ((k : ℝ) + 1 / 2) * ((-1 : ℝ) ^ k * Ring.choose (-(1 / 2) : ℝ) k) := by
        rw [hchoose]
        ring
      _ = ((k : ℝ) + 1) * ((Nat.centralBinom (k + 1) : ℝ) / 4 ^ (k + 1)) := by
        rw [ih, pow_succ, ← mul_div_assoc ((k : ℝ) + 1), hcentral]
        have hfour : (4 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hfour]
        ring

/-- The central-binomial Taylor series sums to the normalization factor for
`0 ≤ y < 1`. -/
theorem normalization_factor_has_sum {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun k : ℕ => (Nat.centralBinom k : ℝ) * (y / 4) ^ k)
      ((1 - y) ^ (-(1 / 2) : ℝ)) := by
  have hm : (-y : ℝ) ∈ Metric.eball 0 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg hy] using hy1
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-(1 / 2) : ℝ))).hasSum_sub hm
  simp only [binomialSeries_apply, sub_zero, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, ← sub_eq_add_neg] at hs
  convert hs using 1
  funext k
  calc
    _ = (Nat.centralBinom k : ℝ) / 4 ^ k * y ^ k := by rw [div_pow]; ring
    _ = _ := by rw [← signed_half_choose k, neg_pow]; ring

/-- On the normalization interval in [LloydEtAl2020], supplementary Eq. (S5),
the actual Taylor remainder is at most `2 * y ^ terms`. -/
theorem normalization_taylor_error_le {y : ℝ} (hy : 0 ≤ y) (hy₂ : y ≤ 1 / 2)
    (terms : ℕ) :
    |(1 - y) ^ (-(1 / 2) : ℝ) - normalizationTaylor terms y| ≤ 2 * y ^ terms := by
  let term (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) * (y / 4) ^ k
  have hy1 : y < 1 := by linarith
  have hf : HasSum term ((1 - y) ^ (-(1 / 2) : ℝ)) := normalization_factor_has_sum hy hy1
  have htail : Summable (fun k : ℕ => term (k + terms)) :=
    (summable_nat_add_iff terms).2 hf.summable
  have hgeom := (summable_geometric_of_lt_one hy hy1).mul_left (y ^ terms)
  have hterm (k : ℕ) : term k ≤ y ^ k := by
    have hle : (Nat.centralBinom k : ℝ) ≤ (4 : ℝ) ^ k := by
      exact_mod_cast Nat.centralBinom_le_four_pow k
    dsimp [term]
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)).2
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hle (pow_nonneg hy _)
  have hcomp : (∑' k : ℕ, term (k + terms)) ≤ ∑' k : ℕ, y ^ terms * y ^ k := by
    apply htail.tsum_mono hgeom
    intro k
    simpa only [pow_add, mul_comm] using hterm (k + terms)
  have hsplit := hf.summable.sum_add_tsum_nat_add terms
  rw [hf.tsum_eq] at hsplit
  have hdiff : (1 - y) ^ (-(1 / 2) : ℝ) - normalizationTaylor terms y =
      ∑' k : ℕ, term (k + terms) := by
    change (1 - y) ^ (-(1 / 2) : ℝ) - (∑ k ∈ Finset.range terms, term k) = _
    linarith
  rw [hdiff, abs_of_nonneg (tsum_nonneg fun k => by
    dsimp [term]
    positivity)]
  calc
    _ ≤ ∑' k : ℕ, y ^ terms * y ^ k := hcomp
    _ = y ^ terms * (1 - y)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hy hy1]
    _ ≤ 2 * y ^ terms := by
      have hinv : (1 - y)⁻¹ ≤ 2 := by
        rw [← one_div, div_le_iff₀ (show 0 < 1 - y by linarith)]
        linarith
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hinv (pow_nonneg hy terms)

/-- For `0 < ε ≤ 1`, a single choice of logarithmically many terms uniformly approximates
the normalization factor of [LloydEtAl2020], supplementary Eq. (S5). -/
theorem normalization_taylor_log_degree :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ terms : ℕ,
      (terms : ℝ) ≤ C * Real.logb 2 (1 / ε) + C ∧
        ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
          |(1 - y) ^ (-(1 / 2) : ℝ) - normalizationTaylor terms y| ≤ ε := by
  obtain ⟨C, hC, hterms⟩ :=
    Qatlib.Papers.NonlinearDE20.ErrorAnalysis.Taylor.taylor_degree_small_tolerance
  refine ⟨C, hC, ?_⟩
  intro ε hε hε₁
  obtain ⟨terms, hdegree, hbudget⟩ := hterms ε hε hε₁
  exact ⟨terms, hdegree, fun y hy hy₂ =>
    (normalization_taylor_error_le hy hy₂ terms).trans (hbudget y hy hy₂)⟩

section NormalizationDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

/-- The extra real coordinate in [LloydEtAl2020], supplementary Eq. (S5), has the stated
derivative along a complex trajectory. The conjugate-symmetric bracket is written as
twice the real part of the inner product, with the factor of two canceled. -/
theorem normalization_coordinate_has_deriv_within_at {trajectory : ℝ → E} {velocity : E}
    {times : Set ℝ} {t : ℝ} (hderiv : HasDerivWithinAt trajectory velocity times t)
    (hnorm : ‖trajectory t‖ ^ 2 ≤ 1 / 2) :
    HasDerivWithinAt (fun s => Real.sqrt (1 - ‖trajectory s‖ ^ 2))
      (-(1 - ‖trajectory t‖ ^ 2) ^ (-(1 / 2) : ℝ) * (⟪trajectory t, velocity⟫_ℂ).re)
      times t := by
  have hpos : 0 < 1 - ‖trajectory t‖ ^ 2 := by linarith
  have hactual := (hderiv.norm_sq.const_sub 1).sqrt hpos.ne'
  have hinner : ⟪trajectory t, velocity⟫_ℝ = (⟪trajectory t, velocity⟫_ℂ).re := rfl
  have hcoeff :
      -(2 * (⟪trajectory t, velocity⟫_ℂ).re) /
          (2 * Real.sqrt (1 - ‖trajectory t‖ ^ 2)) =
        -(1 - ‖trajectory t‖ ^ 2) ^ (-(1 / 2) : ℝ) *
          (⟪trajectory t, velocity⟫_ℂ).re := by
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt (1 - ‖trajectory t‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp
  simpa only [hinner, hcoeff] using hactual

/-- A bounded velocity and the normalization window of [LloydEtAl2020], supplementary
Eq. (S5), permit one Taylor degree for the full coordinate derivative on the time set.
The velocity bound enters through the scalar tolerance `ε / (1 + B)`. -/
theorem normalization_taylor_derivative_log_degree
    (trajectory velocity : ℝ → E) (times : Set ℝ)
    (hderiv : ∀ t ∈ times, HasDerivWithinAt trajectory (velocity t) times t)
    (hnorm : ∀ t ∈ times, ‖trajectory t‖ ^ 2 ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ B ε : ℝ, 0 ≤ B → 0 < ε → ε ≤ 1 →
        (∀ t ∈ times, ‖velocity t‖ ≤ B) → ∃ terms : ℕ,
          (terms : ℝ) ≤ C * Real.logb 2 ((1 + B) / ε) + C ∧
          ∀ t ∈ times, ∃ derivative : ℝ,
            HasDerivWithinAt (fun s => Real.sqrt (1 - ‖trajectory s‖ ^ 2)) derivative times t ∧
            |derivative + normalizationTaylor terms (‖trajectory t‖ ^ 2) *
              (⟪trajectory t, velocity t⟫_ℂ).re| ≤ ε := by
  obtain ⟨C, hC, hterms⟩ := normalization_taylor_log_degree
  refine ⟨C, hC, ?_⟩
  intro B ε hB hε hε₁ hvelocity
  have hfactor : 0 < 1 + B := by linarith
  have htolerance : 0 < ε / (1 + B) := div_pos hε hfactor
  have htolerance₁ : ε / (1 + B) ≤ 1 := (div_le_iff₀ hfactor).2 (by linarith)
  obtain ⟨terms, hdegree, happrox⟩ :=
    hterms (ε / (1 + B)) htolerance htolerance₁
  have hreciprocal : 1 / (ε / (1 + B)) = (1 + B) / ε := by field_simp
  rw [hreciprocal] at hdegree
  refine ⟨terms, hdegree, ?_⟩
  intro t ht
  let y := ‖trajectory t‖ ^ 2
  let bracket := (⟪trajectory t, velocity t⟫_ℂ).re
  refine ⟨-(1 - y) ^ (-(1 / 2) : ℝ) * bracket,
    normalization_coordinate_has_deriv_within_at (hderiv t ht) (hnorm t ht), ?_⟩
  have hnorm₁ : ‖trajectory t‖ ≤ 1 := by
    nlinarith [hnorm t ht, sq_nonneg (‖trajectory t‖ - 1)]
  have hbracket : |bracket| ≤ B := by
    change |⟪trajectory t, velocity t⟫_ℝ| ≤ B
    calc
      _ ≤ ‖trajectory t‖ * ‖velocity t‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * B := mul_le_mul hnorm₁ (hvelocity t ht) (norm_nonneg _) (by norm_num)
      _ = B := one_mul _
  change |-(1 - y) ^ (-(1 / 2) : ℝ) * bracket + normalizationTaylor terms y * bracket| ≤ ε
  rw [show -(1 - y) ^ (-(1 / 2) : ℝ) * bracket + normalizationTaylor terms y * bracket =
      -((1 - y) ^ (-(1 / 2) : ℝ) - normalizationTaylor terms y) * bracket by ring, abs_mul, abs_neg]
  calc
    _ ≤ ε / (1 + B) * B := mul_le_mul (happrox y (sq_nonneg _) (hnorm t ht))
       hbracket (abs_nonneg _) htolerance.le
    _ ≤ ε / (1 + B) * (1 + B) :=
      mul_le_mul_of_nonneg_left (by linarith) htolerance.le
    _ = ε := div_mul_cancel₀ ε hfactor.ne'

/-- Integrating the Taylor-truncated derivative of supplementary Eq. (S5) in
[LloydEtAl2020] from the exact initial coordinate gives a uniform coordinate error
of at most `ε` on `[a, b]`. The trajectory stays in the paper's normalization
window, and the velocity is continuous and bounded by `B` on the interval. -/
theorem normalization_taylor_integral_log_degree
    (trajectory velocity : ℝ → E) {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt trajectory (velocity t) (Set.Icc a b) t)
    (hnorm : ∀ t ∈ Set.Icc a b, ‖trajectory t‖ ^ 2 ≤ 1 / 2)
    (hvelCont : ContinuousOn velocity (Set.Icc a b)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ B ε : ℝ, 0 ≤ B → 0 < ε → ε ≤ 1 →
        (∀ t ∈ Set.Icc a b, ‖velocity t‖ ≤ B) → ∃ terms : ℕ,
          (terms : ℝ) ≤ C * Real.logb 2 ((1 + B) * (1 + (b - a)) / ε) + C ∧
          ∀ t ∈ Set.Icc a b,
            |Real.sqrt (1 - ‖trajectory t‖ ^ 2) -
              (Real.sqrt (1 - ‖trajectory a‖ ^ 2) +
                ∫ s in a..t, -(normalizationTaylor terms (‖trajectory s‖ ^ 2)) *
                  (⟪trajectory s, velocity s⟫_ℂ).re)| ≤ ε := by
  obtain ⟨C, hC, hterms⟩ :=
    normalization_taylor_derivative_log_degree trajectory velocity (Set.Icc a b) hderiv hnorm
  refine ⟨C, hC, ?_⟩
  intro B ε hB hε hε₁ hvelocity
  let duration := 1 + (b - a)
  have hduration : 0 < duration := by
    dsimp [duration]
    linarith
  let tolerance := ε / duration
  have htolerance : 0 < tolerance := div_pos hε hduration
  have htolerance₁ : tolerance ≤ 1 := (div_le_iff₀ hduration).2 (by
    dsimp [duration]
    linarith)
  obtain ⟨terms, hdegree, herror⟩ := hterms B tolerance hB htolerance htolerance₁ hvelocity
  rw [show (1 + B) / tolerance = (1 + B) * duration / ε by
    change (1 + B) / (ε / duration) = (1 + B) * duration / ε
    field_simp] at hdegree
  refine ⟨terms, hdegree, ?_⟩
  let coordinate (s : ℝ) := Real.sqrt (1 - ‖trajectory s‖ ^ 2)
  let bracket (s : ℝ) := (⟪trajectory s, velocity s⟫_ℂ).re
  let exactRate (s : ℝ) := -(1 - ‖trajectory s‖ ^ 2) ^ (-(1 / 2) : ℝ) * bracket s
  let truncatedRate (s : ℝ) := -normalizationTaylor terms (‖trajectory s‖ ^ 2) * bracket s
  have hrate (s : ℝ) (hs : s ∈ Set.Icc a b) :
      HasDerivWithinAt coordinate (exactRate s) (Set.Icc a b) s :=
    normalization_coordinate_has_deriv_within_at (hderiv s hs) (hnorm s hs)
  have hrateError (s : ℝ) (hs : s ∈ Set.Icc a b) : |exactRate s - truncatedRate s| ≤ tolerance := by
    obtain ⟨d, hd, hbound⟩ := herror s hs
    have hdiff := uniqueDiffOn_Icc hab s hs
    have heq := (hd.derivWithin hdiff).symm.trans ((hrate s hs).derivWithin hdiff)
    rw [heq] at hbound
    simpa only [truncatedRate, bracket, neg_mul, sub_neg_eq_add] using hbound
  have htrajCont : ContinuousOn trajectory (Set.Icc a b) :=
    fun s hs => (hderiv s hs).continuousWithinAt
  have hnormCont : ContinuousOn (fun s => ‖trajectory s‖ ^ 2) (Set.Icc a b) :=
    htrajCont.norm.pow 2
  have hbaseCont : ContinuousOn (fun s => 1 - ‖trajectory s‖ ^ 2) (Set.Icc a b) :=
    continuousOn_const.sub hnormCont
  have hbracketCont : ContinuousOn bracket (Set.Icc a b) :=
    Complex.continuous_re.comp_continuousOn (htrajCont.inner hvelCont)
  have hexactCont : ContinuousOn exactRate (Set.Icc a b) := by
    refine (hbaseCont.rpow_const ?_).neg.mul hbracketCont
    intro s hs
    exact Or.inl (by linarith [hnorm s hs])
  have hTaylorCont : Continuous (normalizationTaylor terms) := by
    unfold normalizationTaylor
    exact continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_id.div_const 4).pow k)
  have htruncCont : ContinuousOn truncatedRate (Set.Icc a b) :=
    (hTaylorCont.comp_continuousOn hnormCont).neg.mul hbracketCont
  intro t ht
  have hsubset : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
  have hexactInt := (hexactCont.mono hsubset).intervalIntegrable_of_Icc ht.1
    (μ := MeasureTheory.volume)
  have htruncInt := (htruncCont.mono hsubset).intervalIntegrable_of_Icc ht.1
    (μ := MeasureTheory.volume)
  have hintegral : (∫ s in a..t, exactRate s) = coordinate t - coordinate a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs => (hrate s (hsubset hs)).continuousWithinAt.mono hsubset) ?_ hexactInt
    intro s hs
    have hs' : s ∈ Set.Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    exact (hrate s (Set.Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
  have hbound : ‖∫ s in a..t, exactRate s - truncatedRate s‖ ≤ tolerance * (t - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr ht.1)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le ht.1] at hs
    simpa only [Real.norm_eq_abs] using hrateError s (hsubset (Set.Ioc_subset_Icc_self hs))
  rw [intervalIntegral.integral_sub hexactInt htruncInt, hintegral, Real.norm_eq_abs] at hbound
  change |coordinate t - (coordinate a + ∫ s in a..t, truncatedRate s)| ≤ ε
  rw [← sub_sub]
  calc
    _ ≤ tolerance * (t - a) := hbound
    _ ≤ tolerance * duration :=
      mul_le_mul_of_nonneg_left (by
        dsimp [duration]
        linarith [ht.2]) htolerance.le
    _ = ε := div_mul_cancel₀ ε hduration.ne'

end NormalizationDerivative

end Qatlib.Papers.NonlinearDE20.ErrorAnalysis
