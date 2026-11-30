/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Fourier approximation of the reciprocal

[ChildsKothariSomma2017], Section 3.1 of the [arXiv version](https://arxiv.org/abs/1511.02306v2).
The Fourier kernel is integrated on a finite rectangle, and the approximation error is
measured in the complex Euclidean norm uniformly on the signed spectral domain.
The shifted Gaussian lattice identity uses the same Fourier phase convention.
Finite-grid discretization and algorithmic costs are outside this module.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Unitary

namespace Qatlib.Papers.LinearSystems15.MainResults.FourierReciprocal

/-- Gaussian Poisson summation at any real frequency and positive mesh spacing, in the
normalization of [ChildsKothariSomma2017], Lemma 13. -/
theorem gaussian_poisson_summation (ω δ : ℝ) (hδ : 0 < δ) :
    (∑' k : ℤ, exp (-(((ω : ℂ) + 2 * (Real.pi : ℂ) * k / δ) ^ 2) / 2)) =
      ((δ : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ)) *
        ∑' k : ℤ, exp (-(((k : ℂ) * δ) ^ 2) / 2 - I * ω * (k * (δ : ℂ))) := by
  let a : ℝ := δ ^ 2 / (2 * Real.pi)
  let b : ℂ := -I * ω * δ / (2 * (Real.pi : ℂ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have haC : (a : ℂ) = (δ : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) := by
    dsimp [a]
    push_cast
    rfl
  have hpower : (a : ℂ) ^ (1 / 2 : ℂ) =
      (δ : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
        simp only [ofReal_div, ofReal_one, ofReal_ofNat],
      ← Complex.ofReal_cpow ha.le, ← Real.sqrt_eq_rpow]
    rw [show Real.sqrt a = δ / Real.sqrt (2 * Real.pi) by
      dsimp only [a]
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hδ.le]]
    push_cast
    rfl
  have hleft (k : ℤ) :
      -((Real.pi : ℂ)) * (a : ℂ) * k ^ 2 + 2 * (Real.pi : ℂ) * b * k =
        -(((k : ℂ) * δ) ^ 2) / 2 - I * ω * (k * (δ : ℂ)) := by
    rw [haC]
    dsimp [b]
    field_simp
    ring
  have hshift : I * b = (ω : ℂ) * δ / (2 * (Real.pi : ℂ)) := by
    dsimp [b]
    rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, mul_neg, I_mul_I]
    ring
  have hright (k : ℤ) :
      -((Real.pi : ℂ)) / (a : ℂ) * (k + I * b) ^ 2 =
        -(((ω : ℂ) + 2 * (Real.pi : ℂ) * k / δ) ^ 2) / 2 := by
    rw [hshift, haC]
    field_simp
    ring
  have h := Complex.tsum_exp_neg_quadratic (a := (a : ℂ))
    (by simpa only [ofReal_re] using ha) b
  simp_rw [hleft, hright, hpower] at h
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne'
  rw [h, one_div, ← mul_assoc, mul_inv_cancel₀ (div_ne_zero hδC hs), one_mul]

open scoped Interval

/-- The truncated Fourier integral in [ChildsKothariSomma2017], equation (21).
The outer variable ranges from zero to `Y` and the inner variable from `-Z` to `Z`. -/
def truncatedFourier (Y Z x : ℝ) : ℂ :=
  (I / (Real.sqrt (2 * Real.pi) : ℂ)) * ∫ y in (0 : ℝ)..Y, ∫ z in -Z..Z,
    (z : ℂ) * exp (-((z : ℂ) ^ 2) / 2) * exp (-I * x * y * z)

/-- Integrating over the time variable of the truncated Fourier integral gives the
single Gaussian integral of [ChildsKothariSomma2017], equation (22). -/
theorem truncated_fourier_eq_integral (Y Z x : ℝ) (hx : x ≠ 0) :
    truncatedFourier Y Z x =
      (1 / ((Real.sqrt (2 * Real.pi) : ℂ) * x)) * ∫ z in -Z..Z,
        exp (-((z : ℂ) ^ 2) / 2) * (1 - exp (-I * x * Y * z)) := by
  let F : ℝ → ℝ → ℂ := fun y z =>
    (z : ℂ) * exp (-((z : ℂ) ^ 2) / 2) * exp (-I * x * y * z)
  have hF : IntegrableOn F.uncurry (uIoc 0 Y ×ˢ uIoc (-Z) Z) := by
    have hc : Continuous F.uncurry := by
      dsimp [F, Function.uncurry]
      fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hI : I ≠ 0 := I_ne_zero
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne'
  unfold truncatedFourier
  change (I / _) * (∫ y in (0 : ℝ)..Y, ∫ z in -Z..Z, F y z) = _
  rw [intervalIntegral_intervalIntegral_swap hF, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  by_cases hz : z = 0
  · simp [hz, F]
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  have hc : -I * (x : ℂ) * z ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hI) hxC) hzC
  have heq (y : ℝ) : -I * (x : ℂ) * y * z = (-I * (x : ℂ) * z) * y := by ring
  simp only [F, heq, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc,
    ofReal_zero, mul_zero, exp_zero]
  field_simp
  ring

/-- The full Gaussian integral with a real Fourier frequency in the paper's convention. -/
private theorem integral_gaussian_phase (t : ℝ) :
    (∫ z : ℝ, exp (-((z : ℂ) ^ 2) / 2) * exp (-I * t * z)) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Real.exp (-(t ^ 2) / 2) := by
  have h := fourierIntegral_gaussian (b := (1 / 2 : ℂ))
    (by norm_num [div_re, normSq_apply]) (-(t : ℂ))
  have hs : ((Real.pi : ℂ) / (1 / 2)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [show (Real.pi : ℂ) / (1 / 2) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
        simp only [ofReal_div, ofReal_one, ofReal_ofNat],
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  rw [hs] at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards [] with z
    rw [mul_comm]
    congr 1 <;> congr 1 <;> ring
  · rw [Complex.ofReal_exp]
    push_cast
    congr 2
    ring

/-- The Fourier truncation has exponentially small errors in the time and Gaussian cutoffs.
The Gaussian tail is bounded using a wider Gaussian, giving exponent `-Z²/4`. -/
theorem truncated_fourier_error (Y Z x : ℝ) (hZ : 0 ≤ Z) (hx : x ≠ 0) :
    ‖truncatedFourier Y Z x - (x⁻¹ : ℝ)‖ ≤
      (Real.exp (-((x * Y) ^ 2) / 2) + 3 * Real.exp (-(Z ^ 2) / 4)) / |x| := by
  let s : ℝ := Real.sqrt (2 * Real.pi)
  let G : ℝ → ℂ := fun z => exp (-((z : ℂ) ^ 2) / 2)
  let H : ℝ → ℂ := fun z => G z * exp (-I * (x * Y : ℝ) * z)
  let B : Set ℝ := Ioc (-Z) Z
  let W : ℝ → ℝ := fun z => Real.exp (-(z ^ 2) / 4)
  let e : ℝ := Real.exp (-(Z ^ 2) / 4)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hG : Integrable G := by
    convert integrable_cexp_neg_mul_sq (b := (2 : ℂ)⁻¹)
      (by norm_num [inv_re, normSq_apply]) using 1
    funext z
    dsimp [G]
    congr 1
    ring
  have hH : Integrable H := by
    convert integrable_cexp_quadratic (b := (2 : ℂ)⁻¹)
      (by norm_num [inv_re, normSq_apply]) (-I * (x * Y : ℝ)) 0 using 1
    funext z
    simp only [H, G, ← Complex.exp_add, add_zero]
    congr 1
    ring
  have hW : Integrable W := by
    convert integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num) using 1
    funext z
    dsimp [W]
    congr 1
    ring
  have hB : MeasurableSet B := measurableSet_Ioc
  have hGint : (∫ z, G z) = (s : ℂ) := by
    simpa [G, s] using integral_gaussian_phase 0
  have hHint : (∫ z, H z) = (s : ℂ) * Real.exp (-((x * Y) ^ 2) / 2) :=
    integral_gaussian_phase (x * Y)
  have htail : ‖∫ z in Bᶜ, (G z - H z)‖ ≤ 3 * e * s := by
    have hpoint (z : ℝ) (hz : z ∈ Bᶜ) : ‖G z - H z‖ ≤ 2 * e * W z := by
      have hsq : Z ^ 2 ≤ z ^ 2 := by
        have hz' : z ≤ -Z ∨ Z < z := by
          change ¬(-Z < z ∧ z ≤ Z) at hz
          simpa only [not_and_or, not_lt, not_le] using hz
        rcases hz' with hz' | hz'
        · nlinarith [mul_nonneg (show 0 ≤ -z - Z by linarith)
            (show 0 ≤ -z + Z by linarith)]
        · nlinarith [mul_nonneg (show 0 ≤ z - Z by linarith)
            (show 0 ≤ z + Z by linarith)]
      have hphase : ‖exp (-I * (x * Y : ℝ) * z)‖ = 1 := by
        rw [Complex.norm_exp]
        simp [mul_re]
      have hg : ‖G z‖ = Real.exp (-(z ^ 2) / 2) := by
        dsimp only [G]
        rw [← show ((-(z ^ 2) / 2 : ℝ) : ℂ) = -((z : ℂ) ^ 2) / 2 by push_cast; rfl,
          Complex.norm_exp_ofReal]
      calc
        ‖G z - H z‖ ≤ ‖G z‖ + ‖H z‖ := norm_sub_le _ _
        _ = 2 * Real.exp (-(z ^ 2) / 2) := by
          dsimp only [H]
          rw [norm_mul, hphase, mul_one, hg]
          ring
        _ ≤ 2 * e * W z := by
          dsimp only [e, W]
          rw [mul_assoc, ← Real.exp_add]
          gcongr
          linarith
    have hWe : Integrable (fun z => (2 * e) * W z) := hW.const_mul _
    have hWi : (∫ z, W z) ≤ (3 / 2) * s := by
      have heq : (∫ z, W z) = Real.sqrt (2 : ℝ) * s := by
        calc
          (∫ z, W z) = Real.sqrt (Real.pi / (1 / 4)) := by
            convert integral_gaussian (1 / 4) using 2
            dsimp [W]
            ring
          _ = _ := by
            dsimp only [s]
            rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
            congr 1
            ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) hs.le
    calc
      ‖∫ z in Bᶜ, (G z - H z)‖ ≤ ∫ z in Bᶜ, ‖G z - H z‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z in Bᶜ, (2 * e) * W z :=
        setIntegral_mono_on (hG.sub hH).norm.integrableOn hWe.integrableOn hB.compl hpoint
      _ ≤ ∫ z, (2 * e) * W z :=
        integral_mono_measure Measure.restrict_le_self (by filter_upwards [] with z; positivity) hWe
      _ = (2 * e) * ∫ z, W z := integral_const_mul _ _
      _ ≤ 3 * e * s := by
        calc
          _ ≤ (2 * e) * ((3 / 2) * s) := mul_le_mul_of_nonneg_left hWi (by positivity)
          _ = _ := by ring
  have hsplit :
      (∫ z in B, (G z - H z)) - (s : ℂ) =
        -(∫ z, H z) - ∫ z in Bᶜ, (G z - H z) := by
    have h := setIntegral_compl hB (hG.sub hH)
    change (∫ z in Bᶜ, (G z - H z)) = (∫ z, (G z - H z)) -
      ∫ z in B, (G z - H z) at h
    rw [integral_sub hG hH, hGint] at h
    linear_combination h
  have hform : truncatedFourier Y Z x - (x⁻¹ : ℝ) =
      (1 / ((s : ℂ) * x)) * ((∫ z in B, (G z - H z)) - (s : ℂ)) := by
    rw [truncated_fourier_eq_integral Y Z x hx,
      intervalIntegral.integral_of_le (show -Z ≤ Z by linarith)]
    have hf (z : ℝ) : G z * (1 - exp (-I * x * Y * z)) = G z - H z := by
      rw [mul_sub, mul_one]
      congr 1
      unfold H
      push_cast
      congr 2
      ring
    change (1 / ((s : ℂ) * x)) *
      (∫ z in B, G z * (1 - exp (-I * x * Y * z))) - (x⁻¹ : ℝ) = _
    simp only [hf, ofReal_inv]
    field_simp
  rw [hform, norm_mul, hsplit, norm_div, norm_one, norm_mul]
  simp only [norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc
    _ ≤ (1 / (s * |x|)) * (s * Real.exp (-((x * Y) ^ 2) / 2) + 3 * e * s) := by
      gcongr
      calc
        _ ≤ ‖-(∫ z, H z)‖ + ‖∫ z in Bᶜ, (G z - H z)‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_neg, hHint, norm_mul]
          simp only [norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos (Real.exp_pos _)]
          exact add_le_add_right htail _
    _ = _ := by
      dsimp only [e]
      field_simp

/-- One pair of positive cutoffs of the orders in [ChildsKothariSomma2017], Lemma 12,
works simultaneously at every real frequency with `κ⁻¹ ≤ |x|`. -/
theorem reciprocal_approximation_uniform (κ ε : ℝ) (hκ : 1 ≤ κ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    let L := Real.log (4 * κ / ε)
    let Y := κ * Real.sqrt (2 * L)
    let Z := 2 * Real.sqrt L
    0 < Y ∧ 0 < Z ∧ ∀ x : ℝ, κ⁻¹ ≤ |x| →
      ‖truncatedFourier Y Z x - (x⁻¹ : ℝ)‖ ≤ ε := by
  dsimp only
  set L := Real.log (4 * κ / ε)
  set Y := κ * Real.sqrt (2 * L)
  set Z := 2 * Real.sqrt L
  have hκ₀ : 0 < κ := by linarith
  have hlog : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  refine ⟨hY, hZ, fun x hx => ?_⟩
  have hx₀ : 0 < |x| := (inv_pos.mpr hκ₀).trans_le hx
  have hκx : 1 ≤ |x| * κ := by rwa [inv_eq_one_div, div_le_iff₀ hκ₀] at hx
  have hsq : 2 * L ≤ (x * Y) ^ 2 := by
    dsimp only [Y]
    rw [← mul_assoc, mul_pow, Real.sq_sqrt (by positivity),
      ← sq_abs (x * κ), abs_mul, abs_of_pos hκ₀]
    nlinarith [mul_nonneg (show 0 ≤ (|x| * κ) ^ 2 - 1 by
        nlinarith [sq_nonneg (|x| * κ - 1)])
      (show 0 ≤ 2 * L by positivity)]
  have hZsq : Z ^ 2 / 4 = L := by
    dsimp only [Z]
    rw [mul_pow, Real.sq_sqrt hlog.le]
    ring
  have hexp : Real.exp (-L) = ε / (4 * κ) := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  refine (truncated_fourier_error Y Z x hZ.le (abs_pos.mp hx₀)).trans ?_
  apply (div_le_iff₀ hx₀).mpr
  have ht : Real.exp (-((x * Y) ^ 2) / 2) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [show -(Z ^ 2) / 4 = -L by linarith, hexp]
  rw [hexp] at ht
  have hbound : 4 * (ε / (4 * κ)) ≤ ε * |x| := by
    rw [show 4 * (ε / (4 * κ)) = ε * κ⁻¹ by field_simp]
    exact mul_le_mul_of_nonneg_left hx hε.le
  linarith

open scoped Matrix.Norms.L2Operator in
/-- Applying the Fourier approximation in a unitary eigenbasis approximates the
inverse in spectral norm with the same uniform error. -/
theorem spectral_reciprocal_approximation {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (eigenvalues : n → ℝ) (κ ε : ℝ) (hκ : 1 ≤ κ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hgap : ∀ i, κ⁻¹ ≤ |eigenvalues i|) :
    let L := Real.log (4 * κ / ε)
    let Y := κ * Real.sqrt (2 * L)
    let Z := 2 * Real.sqrt L
    let C := conjStarAlgAut ℂ (Matrix n n ℂ) U
    ‖C (Matrix.diagonal fun i => truncatedFourier Y Z (eigenvalues i)) -
      C (Matrix.diagonal fun i => ((eigenvalues i)⁻¹ : ℝ))‖ ≤ ε := by
  dsimp only
  let C := conjStarAlgAut ℂ (Matrix n n ℂ) U
  change ‖C _ - C _‖ ≤ ε
  rw [← map_sub, StarAlgEquiv.norm_map C,
    Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hε.le).2 fun i =>
    (reciprocal_approximation_uniform κ ε hκ hε hε₁).2.2 (eigenvalues i) (hgap i)

end Qatlib.Papers.LinearSystems15.MainResults.FourierReciprocal
