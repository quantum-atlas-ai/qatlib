/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.RoundingSign
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-!
# Finite conditional rounding and the Gaussian score law

The source rounds coordinates independently with each decoded sign mean
equal to the clipped coordinate. Gaussian reflection shows that the
existing encoding induces the same unconditional sign-table law. This
identifies the integral of any multilinear extension with the clipped
Gaussian integral in Eq. (2) of the fixed Raz–Tal report.
-/

namespace Qatlib.Papers.BQPvsPHRaz18.OracleSep

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel

/-- The conditional sign-table law on a prescribed finite coordinate set. -/
noncomputable def roundingLaw {I : Type} [Fintype I] (x : I → ℝ) :
    Measure (I → Bool) := Measure.pi (fun i => roundingCoin (x i))

/-- The conditional expectation of a square-free sign monomial under the source product law. -/
theorem rounding_monomial {I : Type} [Fintype I] (x : I → ℝ) (S : Finset I) :
    (∫ b : I → Bool, ∏ i ∈ S, signVal (b i) ∂roundingLaw x) =
      ∏ i ∈ S, trnc (x i) := by
  classical
  let μ (i : I) := roundingCoin (x i)
  let _ (i : I) : IsProbabilityMeasure (μ i) := rounding_coin_probability (x i)
  let f (i : I) (b : Bool) := if i ∈ S then signVal b else 1
  have hProduct (b : I → Bool) :
      (∏ i, f i (b i)) = ∏ i ∈ S, signVal (b i) := by
    unfold f
    rw [← Finset.prod_filter]
    simp
  have hAvg (i : I) : (∫ b, f i b ∂μ i) = if i ∈ S then trnc (x i) else 1 := by
    by_cases hi : i ∈ S
    · simpa [f, μ, hi] using rounding_expectation (x i)
    · have hf : f i = fun _ => 1 := by
        funext b
        simp [f, hi]
      rw [hf, ite_eq_right hi, integral_const, probReal_univ, one_smul]
  change (∫ b : I → Bool, ∏ i ∈ S, signVal (b i) ∂Measure.pi μ) =
    ∏ i ∈ S, trnc (x i)
  simp_rw [← hProduct]
  rw [integral_fintype_prod_eq_prod f]
  simp_rw [hAvg]
  rw [← Finset.prod_filter]
  simp

/-- The exact conditional averaging identity underlying Eq. (2). -/
theorem rounding_multilinear {I : Type} [Fintype I] (x : I → ℝ) (c : Finset I → ℝ) :
    (∫ b : I → Bool, mlextOfCoeff c (fun i => signVal (b i)) ∂roundingLaw x) =
      mlextOfCoeff c (fun i => trnc (x i)) := by
  classical
  let _ (i : I) : IsProbabilityMeasure (roundingCoin (x i)) := rounding_coin_probability (x i)
  let _ : IsProbabilityMeasure (roundingLaw x) := by
    unfold roundingLaw
    infer_instance
  unfold mlextOfCoeff
  rw [integral_finsetSum _ (fun s _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_const_mul, rounding_monomial]

/-- Reflection fixes the actual centered Gaussian, including singular covariance. -/
theorem gaussian_reflection (n : ℕ) (ε : ℝ) :
    (gaussianForrelation n ε).map (fun z => -z) = gaussianForrelation n ε := by
  let E := EuclideanSpace ℝ (PIdx n)
  let G : Measure E := multivariateGaussian 0 (forrelCov n ε)
  let _ : IsGaussian G := by
    change IsGaussian (multivariateGaussian (0 : E) (forrelCov n ε))
    infer_instance
  let L : E →L[ℝ] E := -ContinuousLinearMap.id ℝ E
  change (G.map (fun z => -z)) = G
  apply IsGaussian.ext
  · change (∫ z, z ∂G.map L) = ∫ z, z ∂G
    rw [L.integral_id_map IsGaussian.integrable_id]
    change L (∫ z, z ∂multivariateGaussian 0 (forrelCov n ε)) =
      ∫ z, z ∂multivariateGaussian 0 (forrelCov n ε)
    rw [integral_id_multivariateGaussian, map_zero]
  · ext x y
    change covarianceBilin (G.map L) x y = covarianceBilin G x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id L]
    have hL : L.adjoint = L := by simp [L, ContinuousLinearMap.adjoint_id]
    rw [hL]
    simp [L]

/-- Clipping commutes with scalar sign inversion. -/
private theorem trnc_reflection (x : ℝ) : trnc (-x) = -trnc x := by
  unfold trnc
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Fixed-coordinate rounded output probabilities are a measurable function of the input. -/
theorem measurable_rounding_coin : Measurable roundingCoin := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [roundingCoin, coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have h : Measurable (fun x : ℝ => (1 - trnc x) / 2) := by
    unfold trnc
    fun_prop
  exact h.ennreal_ofReal.mul_const _ |>.add
    ((measurable_const.sub h).ennreal_ofReal.mul_const _)

/-- The mass of a fixed sign table is the product of the coordinate masses. -/
private theorem rounding_law_singleton {I : Type} [Fintype I] (x : I → ℝ) (b : I → Bool) :
    roundingLaw x {b} = ∏ i, roundingCoin (x i) {b i} := by
  let _ (i : I) : IsProbabilityMeasure (roundingCoin (x i)) := rounding_coin_probability (x i)
  have hSet : ({b} : Set (I → Bool)) = Set.univ.pi (fun i => {b i}) := by
    ext y
    simp [funext_iff]
  rw [hSet, roundingLaw, Measure.pi_pi]

/-- The full finite conditional rounding law is a measurable kernel. -/
theorem measurable_rounding_law {I : Type} [Fintype I] : Measurable (roundingLaw (I := I)) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let a := (Set.toFinite s).toFinset
  have hSet : (↑a : Set (I → Bool)) = s := Set.Finite.coe_toFinset _
  have hEval (x : I → ℝ) : roundingLaw x s =
      ∑ b ∈ a, ∏ i, roundingCoin (x i) {b i} := by
    rw [← hSet, ← sum_measure_singleton]
    simp_rw [rounding_law_singleton]
  simp_rw [hEval]
  exact Finset.measurable_sum _ fun b _ => Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_coe (MeasurableSet.singleton (b i))).comp
      (measurable_rounding_coin.comp (measurable_pi_apply i))

/-- The sign-table distribution formed directly using the conditional sign convention in the source. -/
noncomputable def sourceRoundingDistribution (n : ℕ) (ε : ℝ) : Measure (PIdx n → Bool) :=
  (gaussianForrelation n ε).bind (fun z => roundingLaw (fun i => z i))

/-- Global sign inversion of the unobserved centered Gaussian makes the two output laws identical. -/
theorem source_rounding_eq_locked (n : ℕ) (ε : ℝ) :
    sourceRoundingDistribution n ε = forrelD n ε := by
  let R (z : EuclideanSpace ℝ (PIdx n)) := roundingLaw (fun i => z i)
  have hm : Measurable R :=
    measurable_rounding_law.comp (Measurable.of_eval fun i => by fun_prop)
  have h := Measure.bind_map
    (m := gaussianForrelation n ε) (f := fun z => -z) (g := R)
    (by fun_prop) hm.aemeasurable
  rw [gaussian_reflection] at h
  have hR (z : EuclideanSpace ℝ (PIdx n)) :
      R (-z) = Measure.pi (fun p => coin ((1 + trnc (z p)) / 2)) := by
    unfold R roundingLaw roundingCoin
    congr 1
    funext i
    change coin ((1 - trnc ((-z) i)) / 2) = coin ((1 + trnc (z i)) / 2)
    rw [show (-z) i = -z i from rfl, trnc_reflection, sub_neg_eq_add]
  change (gaussianForrelation n ε).bind R = _
  rw [h]
  exact congrArg ((gaussianForrelation n ε).bind) (funext hR)

/-- Equation (2) for the actual locked rounded law and any multilinear coefficients. -/
theorem locked_rounding_multilinear (n : ℕ) (ε : ℝ) (c : Finset (PIdx n) → ℝ) :
    (∫ b, mlextOfCoeff c (fun i => signVal (b i)) ∂forrelD n ε) =
      ∫ z : EuclideanSpace ℝ (PIdx n), mlextOfCoeff c (fun i => trnc (z i))
        ∂gaussianForrelation n ε := by
  rw [← source_rounding_eq_locked]
  let G := gaussianForrelation n ε
  let _ : IsProbabilityMeasure G := by
    change IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (PIdx n)) (forrelCov n ε))
    infer_instance
  let R : Kernel (EuclideanSpace ℝ (PIdx n)) (PIdx n → Bool) :=
    ⟨fun z => roundingLaw (fun i => z i),
      measurable_rounding_law.comp (Measurable.of_eval fun i => by fun_prop)⟩
  let C : Kernel Unit (EuclideanSpace ℝ (PIdx n)) := Kernel.const Unit G
  let _ : IsMarkovKernel R := ⟨fun z => by
    change IsProbabilityMeasure (roundingLaw (fun i => z i))
    let _ (i : PIdx n) : IsProbabilityMeasure (roundingCoin (z i)) := rounding_coin_probability (z i)
    unfold roundingLaw
    infer_instance⟩
  let _ : IsMarkovKernel C := by
    change IsMarkovKernel (Kernel.const Unit G)
    infer_instance
  have hInt : Integrable (fun b : PIdx n → Bool => mlextOfCoeff c (fun i => signVal (b i)))
      ((R ∘ₖ C) ()) := Integrable.of_finite
  change (∫ b, mlextOfCoeff c (fun i => signVal (b i)) ∂((R ∘ₖ C) ())) = _
  rw [Kernel.integral_comp hInt]
  exact integral_congr_ae (ae_of_all _ fun z => rounding_multilinear (fun i => z i) c)

/-- Equation (2) stated using the paper's Fourier-defined multilinear extension. -/
theorem fixed_rounding_identity (n : ℕ) (f : (PIdx n → Bool) → ℝ) :
    (∫ b, mlext f (fun i => signVal (b i)) ∂forrelD n (eps n)) =
      ∫ z : EuclideanSpace ℝ (PIdx n), mlext f (fun i => trnc (z i))
        ∂gaussianForrelation n (eps n) :=
  locked_rounding_multilinear n (eps n) (fourierCoeff f)

end Qatlib.Papers.BQPvsPHRaz18.OracleSep
