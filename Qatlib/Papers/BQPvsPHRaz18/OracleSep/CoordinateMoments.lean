/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.GaussianScore
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

/-!
# Second and fourth moments of the source coordinates

The covariance supplies the second moment. The real Gaussian moment
generating function supplies the fourth moment, including zero variance.
-/

namespace Qatlib.Papers.BQPvsPHRaz18.OracleSep

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel

/-- The centered real Gaussian has fourth moment three times its variance squared. -/
theorem gaussian_fourth_moment (v : ℝ≥0) :
    (∫ t : ℝ, t ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  calc
    _ = iteratedDeriv 4 (mgf (fun t : ℝ => t) (gaussianReal 0 v)) 0 := by
      rw [iteratedDeriv_mgf_zero] <;> simp
    _ = 3 * (v : ℝ) ^ 2 := by
      let a : ℝ := v
      let e (t : ℝ) := Real.exp (a * t ^ 2 / 2)
      have dp2 (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_id t).fun_pow 2
      have dp3 (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
        simpa using (hasDerivAt_id t).fun_pow 3
      have de (t : ℝ) : HasDerivAt e (a * t * e t) t := by
        have hg : HasDerivAt (fun x : ℝ => a * x ^ 2 / 2) (a * t) t := by
          convert ((dp2 t).const_mul a).div_const 2 using 1
          ring
        simpa [e, mul_comm] using hg.exp
      have d0 : deriv e = fun t => a * t * e t := funext fun t => (de t).deriv
      have d1 : deriv (fun t => a * t * e t) = fun t => (a + a ^ 2 * t ^ 2) * e t := by
        funext t
        have hp : HasDerivAt (fun y : ℝ => a * y) a t := by
          simpa using (hasDerivAt_id t).const_mul a
        convert (hp.mul (de t)).deriv using 1
        ring
      have d2 : deriv (fun t => (a + a ^ 2 * t ^ 2) * e t) =
          fun t => (3 * a ^ 2 * t + a ^ 3 * t ^ 3) * e t := by
        funext t
        have hp : HasDerivAt (fun y : ℝ => a + a ^ 2 * y ^ 2) (a ^ 2 * (2 * t)) t :=
          ((dp2 t).const_mul (a ^ 2)).const_add a
        convert (hp.mul (de t)).deriv using 1
        ring
      have d3 : deriv (fun t => (3 * a ^ 2 * t + a ^ 3 * t ^ 3) * e t) =
          fun t => (3 * a ^ 2 + 6 * a ^ 3 * t ^ 2 + a ^ 4 * t ^ 4) * e t := by
        funext t
        have hp : HasDerivAt (fun y : ℝ => 3 * a ^ 2 * y + a ^ 3 * y ^ 3)
            (3 * a ^ 2 + a ^ 3 * (3 * t ^ 2)) t := by
          simpa using ((hasDerivAt_id t).const_mul (3 * a ^ 2)).fun_add
            ((dp3 t).const_mul (a ^ 3))
        convert (hp.mul (de t)).deriv using 1
        ring
      rw [mgf_fun_id_gaussianReal]
      simp only [zero_mul, zero_add]
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      change deriv (deriv (deriv (deriv e))) 0 = _
      rw [d0, d1, d2, d3]
      simp [e, a]

/-- The covariance of every source coordinate with itself is the common scale. -/
private theorem covariance_diagonal (n : ℕ) (ε : ℝ) (i : PIdx n) :
    forrelCov n ε i i = ε := by
  cases i <;> simp [forrelCov]

/-- Every coordinate of the actual Gaussian is square integrable and has second moment ε. -/
theorem source_coordinate_second {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (i : PIdx n) :
    (∫ z : EuclideanSpace ℝ (PIdx n), (z i) ^ 2 ∂gaussianForrelation n ε) = ε := by
  simpa only [pow_two, covariance_diagonal] using entry_second (model_covariance_psd hε) i i

/-- Every coordinate of the actual Gaussian has fourth moment three times ε squared. -/
theorem source_coordinate_fourth {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (i : PIdx n) :
    (∫ z : EuclideanSpace ℝ (PIdx n), (z i) ^ 4 ∂gaussianForrelation n ε) = 3 * ε ^ 2 := by
  let G := gaussianForrelation n ε
  have hp : MeasurePreserving (fun z : EuclideanSpace ℝ (PIdx n) => z i) G
      (gaussianReal 0 ε.toNNReal) := by
    change MeasurePreserving _ (multivariateGaussian 0 (forrelCov n ε)) _
    simpa only [covariance_diagonal, PiLp.zero_apply] using
      (measurePreserving_eval_multivariateGaussian (model_covariance_psd hε)
        (μ := (0 : EuclideanSpace ℝ (PIdx n))) (i := i))
  calc
    _ = ∫ t : ℝ, t ^ 4 ∂G.map (fun z => z i) :=
      (integral_map hp.measurable.aemeasurable (by fun_prop)).symm
    _ = _ := by rw [hp.map_eq, gaussian_fourth_moment, Real.coe_toNNReal _ hε]

end Qatlib.Papers.BQPvsPHRaz18.OracleSep
