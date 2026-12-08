/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.ClippingScore
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

/-!
# Expected scores of the two input laws

The uniform sign-table law is the product rounding law at zero. Its mean
score is zero. The two actual input measures then give the signed gap
used in Section 6 and the corresponding mean after affine conversion.
-/

namespace Qatlib.Papers.BQPvsPHRaz18.OracleSep

open MeasureTheory ProbabilityTheory
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel

/-- A fixed vector of zero coordinates gives exactly the uniform independent sign law. -/
theorem uniform_rounding_law (n : ℕ) :
    roundingLaw (fun _ : PIdx n => 0) = uniformSigns (PIdx n) := by
  unfold roundingLaw uniformSigns
  congr 1
  funext i
  norm_num [roundingCoin, trnc]

/-- Claim 6.1 formulated as a genuine expectation under the locked uniform measure. -/
theorem uniform_score_mean (n : ℕ) :
    (∫ b, roundedScore b ∂uniformSigns (PIdx n)) = 0 := by
  have h := rounding_multilinear (fun _ : PIdx n => 0) (scoreCoefficients n)
  rw [uniform_rounding_law] at h
  have hup (b : PIdx n → Bool) :
      mlextOfCoeff (scoreCoefficients n) (fun p => signVal (b p)) = roundedScore b :=
    score_polynomial n (WithLp.toLp 2 (fun p => signVal (b p)))
  simp_rw [hup] at h
  have hzero : mlextOfCoeff (scoreCoefficients n) (fun _ => (0 : ℝ)) = 0 := by
    simpa [score] using score_polynomial n (0 : EuclideanSpace ℝ (PIdx n))
  simpa [trnc, hzero] using h

/-- Both native sign-table laws have unit total mass. -/
theorem full_rounding_prob {I : Type} [Fintype I] (x : I → ℝ) :
    IsProbabilityMeasure (roundingLaw x) := by
  let _ (i : I) : IsProbabilityMeasure (roundingCoin (x i)) := rounding_coin_probability (x i)
  unfold roundingLaw
  infer_instance

/-- The source rounded sign-table measure is a probability measure. -/
theorem forrel_d_probability (n : ℕ) (ε : ℝ) : IsProbabilityMeasure (forrelD n ε) := by
  rw [← source_rounding_eq_locked]
  unfold sourceRoundingDistribution
  let _ : IsProbabilityMeasure (gaussianForrelation n ε) := by
    change IsProbabilityMeasure
      (multivariateGaussian (0 : EuclideanSpace ℝ (PIdx n)) (forrelCov n ε))
    infer_instance
  apply isProbabilityMeasure_bind
  · exact (measurable_rounding_law.comp (Measurable.of_eval fun i => by fun_prop)).aemeasurable
  · exact ae_of_all _ fun z => full_rounding_prob (fun i => z i)

/-- For the true finite table laws, affine conversion sends signed score mean to acceptance mean. -/
theorem affine_score_mean {n : ℕ} (μ : Measure (PIdx n → Bool)) [IsProbabilityMeasure μ] :
    (∫ b, (1 + roundedScore b) / 2 ∂μ) = (1 + ∫ b, roundedScore b ∂μ) / 2 := by
  rw [integral_div, integral_add (integrable_const _) Integrable.of_finite]
  simp

/-- The two true table laws differ in their signed score means by at least ε/2. -/
theorem signed_score_gap (n : ℕ) (hn : 1 ≤ n) :
    eps n / 2 ≤ (∫ b, roundedScore b ∂forrelD n (eps n)) -
      ∫ b, roundedScore b ∂uniformSigns (PIdx n) := by
  rw [uniform_score_mean, sub_zero]
  exact fixed_rounded_score_lower hn

/-- The corresponding affine acceptance values differ in mean by at least ε/4. -/
theorem affine_score_gap (n : ℕ) (hn : 1 ≤ n) :
    eps n / 4 ≤ (∫ b, (1 + roundedScore b) / 2 ∂forrelD n (eps n)) -
      ∫ b, (1 + roundedScore b) / 2 ∂uniformSigns (PIdx n) := by
  let _ : IsProbabilityMeasure (forrelD n (eps n)) := forrel_d_probability n (eps n)
  let _ : IsProbabilityMeasure (uniformSigns (PIdx n)) := by
    rw [← uniform_rounding_law]
    exact full_rounding_prob (fun _ => 0)
  rw [affine_score_mean, affine_score_mean]
  linarith [signed_score_gap n hn]

end Qatlib.Papers.BQPvsPHRaz18.OracleSep
