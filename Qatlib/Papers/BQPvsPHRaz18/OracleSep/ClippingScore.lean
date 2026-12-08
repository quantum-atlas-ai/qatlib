/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.ClippingNorm
public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.ConditionalRounding
public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.CoordinateMoments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

/-!
# The rounded Forrelation score lower bound

This module proves Claim 6.3 of the fixed Raz–Tal report. It combines
Gaussian moments, the normalized finite Walsh bilinear form, and the
exact rounding law to bound the mean after clipping. The generic
truncation estimates for arbitrary multilinear scores are separate.
-/

namespace Qatlib.Papers.BQPvsPHRaz18.OracleSep

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel

variable {n : ℕ} {ε : ℝ}

/-- The Gaussian source has finite coordinate moments of every nonzero even order. -/
private theorem source_power_integrable (i : PIdx n) (k : ℕ) (hk : k ≠ 0) (he : Even k) :
    Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (z i) ^ k) (gaussianForrelation n ε) := by
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (PIdx n)) (forrelCov n ε)
  let L : EuclideanSpace ℝ (PIdx n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have h : MemLp (fun z : EuclideanSpace ℝ (PIdx n) => z i) (k : ℝ≥0∞) G :=
    (IsGaussian.memLp_id G k (by simp)).continuousLinearMap_comp L
  change Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (z i) ^ k) G
  simpa only [Real.norm_eq_abs, he.pow_abs] using h.integrable_norm_pow hk

/-- Squaring the half norm gives the finite sum of squared transformed coordinates. -/
private theorem half_norm_sq (side : Idx n → PIdx n) (f : ℝ → ℝ)
    (z : EuclideanSpace ℝ (PIdx n)) :
    halfNorm side f z ^ 2 = ∑ i, (f (z (side i))) ^ 2 := by
  unfold halfNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- Measurable half norms are square integrable when their coordinate squares are integrable. -/
private theorem half_norm_memLp (side : Idx n → PIdx n) {f : ℝ → ℝ}
    (hf : Measurable f)
    (hi : ∀ i, Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (f (z (side i))) ^ 2)
      (gaussianForrelation n ε)) :
    MemLp (halfNorm side f) 2 (gaussianForrelation n ε) := by
  have hm : Measurable (halfNorm side f) := by
    unfold halfNorm
    fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  simp_rw [half_norm_sq]
  exact integrable_finsetSum _ (fun i _ => hi i)

/-- Uniform positionwise moment bounds give a half-block squared moment bound. -/
private theorem half_norm_integral_sq_le (side : Idx n → PIdx n) (f : ℝ → ℝ) (a : ℝ)
    (hi : ∀ i, Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (f (z (side i))) ^ 2)
      (gaussianForrelation n ε))
    (hb : ∀ i, (∫ z : EuclideanSpace ℝ (PIdx n), (f (z (side i))) ^ 2
       ∂gaussianForrelation n ε) ≤ a) :
    (∫ z, halfNorm side f z ^ 2 ∂gaussianForrelation n ε) ≤ (N n : ℝ) * a := by
  simp_rw [half_norm_sq]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ ≤ ∑ i : Idx n, a := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul]

/-- The real nonnegative square-integrable form of the Cauchy–Schwarz integral inequality. -/
private theorem integral_mul_l2 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z) :
    (∫ z, f z * g z ∂μ) ≤ Real.sqrt (∫ z, (f z) ^ 2 ∂μ) *
      Real.sqrt (∫ z, (g z) ^ 2 ∂μ) := by
  have h :=
    integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
      (ae_of_all _ hf0) (ae_of_all _ hg0) (by simpa using hf) (by simpa using hg)
  simpa [Real.sqrt_eq_rpow, Real.rpow_two] using h

/-- The clipping and raw coordinate transforms have the squared moments needed for the score. -/
private theorem score_coordinate_bounds (hε : 0 ≤ ε) (i : PIdx n) :
    let G := gaussianForrelation n ε
    Integrable (fun z => (z i) ^ 2) G ∧
      Integrable (fun z => (trnc (z i)) ^ 2) G ∧
      Integrable (fun z => (trnc (z i) - z i) ^ 2) G ∧
      (∫ z, (trnc (z i)) ^ 2 ∂G) ≤ ε ∧
      (∫ z, (trnc (z i) - z i) ^ 2 ∂G) ≤ 3 * ε ^ 2 / 16 := by
  let G := gaussianForrelation n ε
  have hs : Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (z i) ^ 2) G :=
    source_power_integrable i 2 (by decide) (by decide)
  have h4 : Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (z i) ^ 4 / 16) G :=
    (source_power_integrable i 4 (by decide) (by decide)).div_const 16
  have hcl : ∀ z : EuclideanSpace ℝ (PIdx n), (trnc (z i)) ^ 2 ≤ (z i) ^ 2 :=
    fun z => (truncation_quartic (z i)).1
  have hd : ∀ z : EuclideanSpace ℝ (PIdx n), (trnc (z i) - z i) ^ 2 ≤ (z i) ^ 4 / 16 := by
    intro z
    rw [← neg_sub, even_two.neg_pow]
    exact (truncation_quartic (z i)).2
  have hc : Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (trnc (z i)) ^ 2) G :=
    hs.mono_nonneg (by unfold trnc; fun_prop) (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hcl)
  have he : Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (trnc (z i) - z i) ^ 2) G :=
    h4.mono_nonneg (by unfold trnc; fun_prop) (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hd)
  refine ⟨hs, hc, he, ?_, ?_⟩
  · exact (integral_mono hc hs hcl).trans_eq (source_coordinate_second hε i)
  · rw [← source_coordinate_fourth hε i, ← integral_div]
    exact integral_mono he h4 hd

/-- The square root defining the half norm is nonnegative. -/
private theorem half_norm_nonneg (side : Idx n → PIdx n) (f : ℝ → ℝ)
    (z : EuclideanSpace ℝ (PIdx n)) : 0 ≤ halfNorm side f z :=
  Real.sqrt_nonneg _

/-- A clipping block and a raw or clipped block contribute at most a quarter of total variance. -/
private theorem integral_cross_quarter {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z)
    (hF : (∫ z, (f z) ^ 2 ∂μ) ≤ m / 16)
    (hG : (∫ z, (g z) ^ 2 ∂μ) ≤ m) :
    (∫ z, f z * g z ∂μ) ≤ m / 4 := by
  calc
    _ ≤ Real.sqrt (∫ z, (f z) ^ 2 ∂μ) * Real.sqrt (∫ z, (g z) ^ 2 ∂μ) :=
      integral_mul_l2 hf hg hf0 hg0
    _ ≤ Real.sqrt (m / 16) * Real.sqrt m := by gcongr
    _ = _ := by
      rw [Real.sqrt_div hm, show Real.sqrt 16 = 4 by norm_num]
      nlinarith [Real.sq_sqrt hm]

/-- The source score's absolute clipping error is at most half the covariance scale in expectation. -/
theorem score_clipping_expectation {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 3) :
    Integrable (fun z : EuclideanSpace ℝ (PIdx n) => |score (trncVec z) - score z|)
       (gaussianForrelation n ε) ∧
    (∫ z : EuclideanSpace ℝ (PIdx n), |score (trncVec z) - score z|
       ∂gaussianForrelation n ε) ≤ ε / 2 := by
  let G := gaussianForrelation n ε
  let total : ℝ := (N n : ℝ) * ε
  let δ (x : ℝ) := trnc x - x
  have hδ : Measurable δ := by unfold δ trnc; fun_prop
  have hcl : Measurable trnc := by unfold trnc; fun_prop
  let A := halfNorm (n := n) Sum.inl δ
  let B := halfNorm (n := n) Sum.inr trnc
  let C := halfNorm (n := n) Sum.inl id
  let D := halfNorm (n := n) Sum.inr δ
  have common (i : PIdx n) :
      Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (z i) ^ 2) G ∧
      Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (trnc (z i)) ^ 2) G ∧
      Integrable (fun z : EuclideanSpace ℝ (PIdx n) => (δ (z i)) ^ 2) G ∧
      (∫ z : EuclideanSpace ℝ (PIdx n), (trnc (z i)) ^ 2 ∂G) ≤ ε ∧
      (∫ z : EuclideanSpace ℝ (PIdx n), (δ (z i)) ^ 2 ∂G) ≤ 3 * ε ^ 2 / 16 :=
    score_coordinate_bounds hε i
  have hA : MemLp A 2 G := half_norm_memLp _ hδ (fun i => (common (.inl i)).2.2.1)
  have hB : MemLp B 2 G := half_norm_memLp _ hcl (fun i => (common (.inr i)).2.1)
  have hC : MemLp C 2 G := half_norm_memLp _ measurable_id (fun i => (common (.inl i)).1)
  have hD : MemLp D 2 G := half_norm_memLp _ hδ (fun i => (common (.inr i)).2.2.1)
  have hN : 0 < (N n : ℝ) := by
    exact_mod_cast (pow_pos (by decide : (0 : ℕ) < 2) n)
  have hm : 0 ≤ total := mul_nonneg hN.le hε
  have hvar : (N n : ℝ) * (3 * ε ^ 2 / 16) ≤ total / 16 := by
    unfold total
    have hθ : 3 * ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε (show 0 ≤ 1 - 3 * ε by linarith)]
    calc
      _ ≤ (N n : ℝ) * (ε / 16) := mul_le_mul_of_nonneg_left (by linarith) hN.le
      _ = _ := by ring
  have hA2 : (∫ z, A z ^ 2 ∂G) ≤ total / 16 := (half_norm_integral_sq_le _ _ _
    (fun i => (common (.inl i)).2.2.1) (fun i => (common (.inl i)).2.2.2.2)).trans hvar
  have hB2 : (∫ z, B z ^ 2 ∂G) ≤ total := half_norm_integral_sq_le _ _ _
    (fun i => (common (.inr i)).2.1) (fun i => (common (.inr i)).2.2.2.1)
  have hC2 : (∫ z, C z ^ 2 ∂G) ≤ total := half_norm_integral_sq_le _ _ _
    (fun i => (common (.inl i)).1) (fun i => (source_coordinate_second hε (.inl i)).le)
  have hD2 : (∫ z, D z ^ 2 ∂G) ≤ total / 16 := (half_norm_integral_sq_le _ _ _
    (fun i => (common (.inr i)).2.2.1) (fun i => (common (.inr i)).2.2.2.2)).trans hvar
  have hAB : (∫ z, A z * B z ∂G) ≤ total / 4 :=
    integral_cross_quarter hm hA hB (half_norm_nonneg _ _) (half_norm_nonneg _ _) hA2 hB2
  have hCD : (∫ z, C z * D z ∂G) ≤ total / 4 := by
    simpa only [mul_comm] using integral_cross_quarter hm hD hC
      (half_norm_nonneg _ _) (half_norm_nonneg _ _) hD2 hC2
  have hABi : Integrable (fun z => A z * B z) G := hA.integrable_mul hB
  have hCDi : Integrable (fun z => C z * D z) G := hC.integrable_mul hD
  have hMajor : Integrable (fun z => (N n : ℝ)⁻¹ * (A z * B z + C z * D z)) G :=
    (hABi.add hCDi).const_mul _
  have hRawMeas : Measurable (fun z : EuclideanSpace ℝ (PIdx n) => score z) := by
    unfold score
    fun_prop
  have hTruncMeas : Measurable (trncVec (n := n)) := by unfold trncVec; fun_prop
  have hErrMeas : Measurable (fun z : EuclideanSpace ℝ (PIdx n) => |score (trncVec z) - score z|) := by
    fun_prop
  have hErr := hMajor.mono_nonneg hErrMeas.aestronglyMeasurable
    (ae_of_all _ fun z => abs_nonneg _) (ae_of_all _ fun z => score_clip_pointwise z)
  refine ⟨hErr, ?_⟩
  calc
    _ ≤ ∫ z, (N n : ℝ)⁻¹ * (A z * B z + C z * D z) ∂G :=
      integral_mono hErr hMajor score_clip_pointwise
    _ = (N n : ℝ)⁻¹ * ((∫ z, A z * B z ∂G) + ∫ z, C z * D z ∂G) := by
      rw [integral_const_mul, integral_add hABi hCDi]
    _ ≤ (N n : ℝ)⁻¹ * (total / 2) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
      linarith
    _ = ε / 2 := by
      unfold total
      field_simp [hN.ne']

/-- The degree-two coefficient table of the source score. -/
noncomputable def scoreCoefficients (n : ℕ) (S : Finset (PIdx n)) : ℝ :=
  (N n : ℝ)⁻¹ * ∑ i : Idx n, ∑ j : Idx n,
    if S = {Sum.inl i, Sum.inr j} then hadEntry i j else 0

/-- The score is the finite multi-affine polynomial with the quadratic coefficients above. -/
theorem score_polynomial (n : ℕ) (z : EuclideanSpace ℝ (PIdx n)) :
    mlextOfCoeff (scoreCoefficients n) (fun p => z p) = score z := by
  classical
  let a : ℝ := (N n : ℝ)⁻¹
  let c (S : Finset (PIdx n)) (i j : Idx n) :=
    if S = {Sum.inl i, Sum.inr j} then hadEntry i j else 0
  change (∑ S : Finset (PIdx n), (a * ∑ i, ∑ j, c S i j) * ∏ p ∈ S, z p) = _
  calc
    _ = a * ∑ S : Finset (PIdx n), ∑ i, ∑ j, c S i j * ∏ p ∈ S, z p := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = a * ∑ i, ∑ j, ∑ S : Finset (PIdx n), c S i j * ∏ p ∈ S, z p := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = score z := by
      unfold score
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single ({Sum.inl i, Sum.inr j} : Finset (PIdx n))]
      · simp [c, Finset.prod_insert]
        ring
      · intro S _ hS
        simp [c, hS]
      · simp

/-- Decode the full Boolean table into the physical real sign score. -/
noncomputable def roundedScore {n : ℕ} (b : PIdx n → Bool) : ℝ :=
  score (WithLp.toLp 2 (fun p => signVal (b p)))

/-- The paper's two sign tables give exactly the same physical score. -/
theorem rounded_score_eq_source {n : ℕ} (b : PIdx n → Bool) :
    roundedScore b = scoreSigns (fun i => b (Sum.inl i)) (fun j => b (Sum.inr j)) := by
  unfold roundedScore score scoreSigns
  rw [card_idx, div_eq_mul_inv, mul_comm]

/-- The score under the locked rounded law equals the clipped real score mean in Eq. (2). -/
theorem rounded_score_identity (n : ℕ) (ε : ℝ) :
    (∫ b, roundedScore b ∂forrelD n ε) =
      ∫ z : EuclideanSpace ℝ (PIdx n), score (trncVec z) ∂gaussianForrelation n ε := by
  have h := locked_rounding_multilinear n ε (scoreCoefficients n)
  simp only [roundedScore, trncVec, ← score_polynomial n]
  exact h

/-- The untruncated score is integrable by Gaussian coordinate square integrability. -/
private theorem source_score_integrable (n : ℕ) (ε : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (PIdx n) => score z) (gaussianForrelation n ε) := by
  let G := gaussianForrelation n ε
  have h (i : PIdx n) : MemLp (fun z : EuclideanSpace ℝ (PIdx n) => z i) 2 G :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (source_power_integrable i 2 (by decide) (by decide))
  unfold score
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact ((h (.inl i)).mul_const (hadEntry i j)).integrable_mul (h (.inr j))

/-- Claim 6.3 at any scale between zero and one third, for the actual output distribution. -/
theorem rounded_score_lower_at_scale (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 3) :
    ε / 2 ≤ ∫ b, roundedScore b ∂forrelD n ε := by
  let G := gaussianForrelation n ε
  let r (z : EuclideanSpace ℝ (PIdx n)) := score z
  let s (z : EuclideanSpace ℝ (PIdx n)) := score (trncVec z)
  obtain ⟨hErr, hBound⟩ := score_clipping_expectation (n := n) hε hsmall
  have hr : Integrable r G := source_score_integrable n ε
  have hrMean : (∫ z, r z ∂G) = ε := score_mean hε
  have hScore : Measurable r := by unfold r score; fun_prop
  have hClip : Measurable (trncVec (n := n)) := by
    have ht : Measurable trnc := by unfold trnc; fun_prop
    unfold trncVec
    fun_prop
  have hs0 : Measurable s := hScore.comp hClip
  have hDiff : Integrable (fun z => r z - s z) G :=
    hErr.mono (hScore.sub hs0).aestronglyMeasurable <| ae_of_all _ fun z => by
      change ‖r z - s z‖ ≤ ‖|s z - r z|‖
      simp [Real.norm_eq_abs, abs_sub_comm]
  have hs : Integrable s G := by
    convert hr.sub hDiff using 1
    funext z
    simp
  have hgap : (∫ z, r z ∂G) - (∫ z, s z ∂G) ≤
      (∫ z : EuclideanSpace ℝ (PIdx n), |s z - r z| ∂G) := by
    rw [← integral_sub hr hs]
    exact integral_mono hDiff hErr fun z => by
      rw [abs_sub_comm]
      exact le_abs_self _
  rw [rounded_score_identity]
  change ε / 2 ≤ ∫ z, s z ∂G
  rw [hrMean] at hgap
  linarith

/-- The source's covariance scale is at most one third at every positive register size. -/
theorem eps_le_one_third {n : ℕ} (hn : 1 ≤ n) : eps n ≤ 1 / 3 := by
  have hN : (2 : ℝ) ≤ (N n : ℝ) := by
    exact_mod_cast (show 2 ≤ N n by
      unfold N
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
  have hLog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h ⊢
    linarith
  have hlog := hLog2.trans (Real.log_le_log (by norm_num) hN)
  have hd : 0 < 24 * Real.log (N n : ℝ) := by linarith
  unfold eps
  rw [div_le_iff₀ hd]
  linarith

/-- Claim 6.3 of the fixed preprint, with its scale and its full rounded sign measure. -/
theorem fixed_rounded_score_lower {n : ℕ} (hn : 1 ≤ n) :
    eps n / 2 ≤ ∫ b, roundedScore b ∂forrelD n (eps n) :=
  rounded_score_lower_at_scale n (eps_nonnegative n) (eps_le_one_third hn)

end Qatlib.Papers.BQPvsPHRaz18.OracleSep
