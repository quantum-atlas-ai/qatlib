/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinNonunitary25.MainResults.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.TimeOrdered.OrderedFrozenSegment

/-!
# Gaussian LCHS kernel bounds

For the explicit Gaussian kernel of [LowSomma2025], Theorem 2,
the real-line mass is at most `exp c` and the shifted-line mass satisfies the
exponential bound of Lemma 8. For continuous Hermitian matrix fields, the
finite-window LCHS operator approximates the full real-line operator in the
spectral norm with a Gaussian tail bound. The estimate leaves the residue
identity relating the full real-line operator to dissipative evolution open.
The definitions are those of the [arXiv v2 preprint](https://arxiv.org/abs/2508.19238v2).
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.LinNonunitary25.MainResults

open Qatlib.Papers.LinNonunitary25.MainResults
open Qatlib.Concepts.LchsSimulation.TimeLchs
open Qatlib.Concepts.LchsSimulation.TimeOrdered
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.OperatorErrors.OperatorError

/-- The Fourier normalization times the prefactor of the Gaussian kernel is `1/π`. -/
private theorem gaussian_prefactor :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 / Real.pi) = Real.pi⁻¹ := by
  have hπ := Real.pi_pos
  have h : Real.sqrt (2 * Real.pi) / Real.pi = Real.sqrt (2 / Real.pi) := by
    calc
      _ = Real.sqrt (2 * Real.pi) / Real.sqrt (Real.pi ^ 2) := by rw [Real.sqrt_sq hπ.le]
      _ = Real.sqrt ((2 * Real.pi) / Real.pi ^ 2) :=
        (Real.sqrt_div (by positivity) _).symm
      _ = _ := by congr 1; field_simp
  rw [← h, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- On a horizontal line, the normalized kernel modulus factors into an exponential
and the reciprocal of the modulus of the quadratic denominator. -/
private theorem gaussian_kernel_line_norm (x y γ c : ℝ) :
    (Real.sqrt (2 * Real.pi))⁻¹ * ‖hatF2 ((x : ℂ) - (y : ℂ) * Complex.I) γ c‖ =
      (Real.exp (c - c * y + (y ^ 2 - (x ^ 2 + 1)) / (4 * γ ^ 2)) / Real.pi) *
        ‖1 + ((x : ℂ) - (y : ℂ) * Complex.I) ^ 2‖⁻¹ := by
  rw [hatF2, norm_mul, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, Complex.norm_exp]
  have hphase : ((c : ℂ) - Complex.I * ((x : ℂ) - (y : ℂ) * Complex.I) * (c : ℂ)).re =
      c - c * y := by simp [Complex.mul_re, Complex.mul_im]; ring
  have hgauss :
      (-((((x : ℂ) - (y : ℂ) * Complex.I) ^ 2 + 1) / (4 * (γ : ℂ) ^ 2))).re =
        (y ^ 2 - (x ^ 2 + 1)) / (4 * γ ^ 2) := by
    rw [show (4 : ℂ) * (γ : ℂ) ^ 2 = ((4 * γ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.neg_re, Complex.div_ofReal_re]
    simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
  rw [hphase, hgauss, Real.exp_add]
  calc
    _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 / Real.pi)) *
        Real.exp (c - c * y) * Real.exp ((y ^ 2 - (x ^ 2 + 1)) / (4 * γ ^ 2)) *
        ‖1 + ((x : ℂ) - (y : ℂ) * Complex.I) ^ 2‖⁻¹ := by ring
    _ = _ := by rw [gaussian_prefactor]; ring

/-- At height `-y`, with `y ≥ 2`, the quadratic kernel denominator dominates `1+x²`. -/
private theorem one_add_sq_le_gaussian_denominator (x y : ℝ) (hy : 2 ≤ y) :
    1 + x ^ 2 ≤ ‖1 + ((x : ℂ) - (y : ℂ) * Complex.I) ^ 2‖ := by
  let z : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
  have hz : 1 + z ^ 2 = (z - Complex.I) * (z + Complex.I) := by
    linear_combination Complex.I_mul_I
  change 1 + x ^ 2 ≤ ‖1 + z ^ 2‖
  rw [hz, norm_mul]
  have hminus : 1 + x ^ 2 ≤ ‖z - Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ y + 2 by linarith)]
  have hplus : 1 + x ^ 2 ≤ ‖z + Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ y - 2 by linarith)]
  calc
    1 + x ^ 2 = Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := by
      rw [← pow_two, Real.sq_sqrt (by positivity)]
    _ ≤ ‖z - Complex.I‖ * ‖z + Complex.I‖ := by
      gcongr <;> rwa [Real.sqrt_le_left (norm_nonneg _)]

/-- The kernel modulus on the real line has the Gaussian envelope times the
normalized Cauchy density. -/
private theorem gaussian_real_majorant (x γ c R : ℝ) (hR : R ^ 2 ≤ x ^ 2) :
    (Real.sqrt (2 * Real.pi))⁻¹ * ‖hatF2 (x : ℂ) γ c‖ ≤
      (Real.exp (c - R ^ 2 / (4 * γ ^ 2)) / Real.pi) * (1 + x ^ 2)⁻¹ := by
  have hz := gaussian_kernel_line_norm x 0 γ c
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_sub] at hz
  rw [hz, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + x ^ 2)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.exp_le_exp.mpr
  have h := div_le_div_of_nonneg_right (show R ^ 2 ≤ x ^ 2 + 1 by linarith) (by positivity :
    0 ≤ 4 * γ ^ 2)
  rw [neg_div]
  linarith

/-- The real-line Gaussian kernel is integrable, and its Fourier-normalized mass
is at most `exp c`, uniformly in the width parameter. This gives the upper
normalization bound in Theorem 2 without evaluating the mass in closed form. -/
public theorem gaussian_kernel_integrable_and_mass_le (γ c : ℝ) :
    Integrable (fun x : ℝ => hatF2 (x : ℂ) γ c) ∧
      alphaInfty (fun x => hatF2 (x : ℂ) γ c) ≤ Real.exp c := by
  let C := Real.exp c / Real.pi
  have hC : Integrable (fun x : ℝ => C * (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul C
  have hb (x : ℝ) : (Real.sqrt (2 * Real.pi))⁻¹ * ‖hatF2 (x : ℂ) γ c‖ ≤ C * (1 + x ^ 2)⁻¹ := by
    simpa only [C, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] using
      gaussian_real_majorant x γ c 0 (by rw [zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg x)
  have hden (x : ℝ) : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show 1 + x ^ 2 ≠ 0 by positivity)
  have hc : Continuous (fun x : ℝ => hatF2 (x : ℂ) γ c) := by
    unfold hatF2
    fun_prop (disch := exact hden _)
  have hnorm : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * ‖hatF2 (x : ℂ) γ c‖) :=
    hC.mono' (continuous_const.mul hc.norm).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hb x)
  refine ⟨?_, ?_⟩
  · apply (integrable_norm_iff hc.aestronglyMeasurable).mp
    have ha : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    simpa only [← mul_assoc, mul_inv_cancel₀ ha, one_mul] using
      hnorm.const_mul (Real.sqrt (2 * Real.pi))
  · rw [alphaInfty, one_div, ← integral_const_mul]
    calc
      _ ≤ ∫ x : ℝ, C * (1 + x ^ 2)⁻¹ := integral_mono hnorm hC hb
      _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq, div_mul_cancel₀ _ Real.pi_ne_zero]

/-- The shifted-line kernel mass at the height `-2cγ²` obeys the exponential
bound in Lemma 8, including the endpoint `cγ² = 1`. -/
public theorem gaussian_kernel_shifted_mass_le (γ c : ℝ) (h : 1 ≤ c * γ ^ 2) :
    let g := fun x : ℝ => hatF2 ((x : ℂ) - ((2 * c * γ ^ 2 : ℝ) : ℂ) * Complex.I) γ c
    Integrable g ∧ (Real.sqrt (2 * Real.pi))⁻¹ * (∫ x : ℝ, ‖g x‖) ≤
      Real.exp (c - c ^ 2 * γ ^ 2) := by
  let y := 2 * c * γ ^ 2
  let g := fun x : ℝ => hatF2 ((x : ℂ) - (y : ℂ) * Complex.I) γ c
  let C := Real.exp (c - c ^ 2 * γ ^ 2) / Real.pi
  have hy : 2 ≤ y := by dsimp [y]; nlinarith only [h]
  have hγ : γ ≠ 0 := by intro he; norm_num [he] at h
  have hC : Integrable (fun x : ℝ => C * (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul C
  have hb (x : ℝ) : (Real.sqrt (2 * Real.pi))⁻¹ *
      ‖hatF2 ((x : ℂ) - (y : ℂ) * Complex.I) γ c‖ ≤ C * (1 + x ^ 2)⁻¹ := by
    rw [gaussian_kernel_line_norm]
    have he : c - c * y + (y ^ 2 - (x ^ 2 + 1)) / (4 * γ ^ 2) =
        c - c ^ 2 * γ ^ 2 - (x ^ 2 + 1) / (4 * γ ^ 2) := by
      dsimp [y]; field_simp [hγ]; ring
    have hd := one_add_sq_le_gaussian_denominator x y hy
    rw [he]
    dsimp [C]
    exact mul_le_mul (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))) Real.pi_pos.le)
      (inv_anti₀ (by positivity) hd) (by positivity) (by positivity)
  have hden (x : ℝ) : (1 : ℂ) + ((x : ℂ) - (y : ℂ) * Complex.I) ^ 2 ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < 1 + x ^ 2).trans_le
      (one_add_sq_le_gaussian_denominator x y hy))
  have hc : Continuous g := by
    unfold g hatF2
    fun_prop (disch := exact hden _)
  have hnorm : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * ‖g x‖) :=
    hC.mono' (continuous_const.mul hc.norm).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hb x)
  change Integrable g ∧ _ * (∫ x : ℝ, ‖g x‖) ≤ _
  refine ⟨?_, ?_⟩
  · apply (integrable_norm_iff hc.aestronglyMeasurable).mp
    have ha : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    simpa only [← mul_assoc, mul_inv_cancel₀ ha, one_mul] using
      hnorm.const_mul (Real.sqrt (2 * Real.pi))
  · rw [← integral_const_mul]
    calc
      _ ≤ ∫ x : ℝ, C * (1 + x ^ 2)⁻¹ := integral_mono hnorm hC hb
      _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq, div_mul_cancel₀ _ Real.pi_ne_zero]

/-- For continuous Hermitian fields, truncating the real-line Gaussian LCHS at
radius `R` has spectral error at most `exp (c - R²/(4γ²))`. The bound is uniform
in the dimension, fields and nonnegative evolution time. It uses the coarser
Gaussian tail envelope obtained by integrating the Cauchy density over the full line. -/
public theorem gaussian_lchs_spectral_truncation {I : Type} [Fintype I] [DecidableEq I]
    (L H : ℝ → Matrix I I ℂ) (hL : Continuous L) (hH : Continuous H)
    (t : ℝ) (ht : 0 ≤ t) (hLH : ∀ u ∈ Set.Icc 0 t, (L u).IsHermitian ∧ (H u).IsHermitian)
    (γ c R : ℝ) (hR : 0 ≤ R) :
    ‖lchsOperatorInfty (fun x => hatF2 (x : ℂ) γ c) L H t -
        lchsOperator (fun x => hatF2 (x : ℂ) γ c) L H R t‖ ≤
      Real.exp (c - R ^ 2 / (4 * γ ^ 2)) := by
  let U := fun x : ℝ => paperEvolution L H (x : ℂ) 0 t
  let f := fun x : ℝ => hatF2 (x : ℂ) γ c • U x
  let a := (Real.sqrt (2 * Real.pi))⁻¹
  let C := Real.exp (c - R ^ 2 / (4 * γ ^ 2)) / Real.pi
  have hgen (z : ℂ) : paperEvolution L H z 0 t =
      orderedEvolution (fun u => (Complex.I * z) • L u + Complex.I • H u) 0 t := by
    simp only [paperEvolution, smul_add, smul_smul]
  have hUcont : Continuous U := by
    have hz : Continuous (fun x : ℝ => Complex.I * (x : ℂ)) :=
      Complex.continuous_ofReal.const_mul Complex.I
    simpa only [U, hgen, Function.comp_def] using!
      (ordered_evolution_entire_parameter L H hL hH 0 t).continuous.comp
        hz
  have hU (x : ℝ) : ‖U x‖ ≤ 1 := by
    change ‖paperEvolution L H (x : ℂ) 0 t‖ ≤ 1
    rw [paperEvolution]
    exact l2_norm_unitary_le_one (orderedEvolution_unitary_on_segment
      (fun u => (x : ℂ) • L u + H u) (by fun_prop) ht
      (fun u hu => ((hLH u hu).1.smul (R := ℝ) (IsSelfAdjoint.all x)).add (hLH u hu).2))
  have hf (x : ℝ) : ‖f x‖ ≤ ‖hatF2 (x : ℂ) γ c‖ := by
    rw [show ‖f x‖ = ‖hatF2 (x : ℂ) γ c‖ * ‖U x‖ from norm_smul _ _]
    exact mul_le_of_le_one_right (norm_nonneg _) (hU x)
  have hk := (gaussian_kernel_integrable_and_mass_le γ c).1
  have hi : Integrable f := hk.norm.mono' (hk.aestronglyMeasurable.smul hUcont.aestronglyMeasurable)
    (Filter.Eventually.of_forall hf)
  let s := Set.Ioc (-R) R
  have hs : MeasurableSet s := measurableSet_Ioc
  have he : (∫ x, f x) - (∫ x in s, f x) = ∫ x in sᶜ, f x := by
    rw [← integral_add_compl hs hi, add_sub_cancel_left]
  simp only [lchsOperatorInfty, lchsOperator, one_div]
  change ‖(a : ℂ) • (∫ x, f x) - (a : ℂ) • (∫ x in (-R)..R, f x)‖ ≤ _
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← smul_sub, he, ← integral_smul]
  have hC : Integrable (fun x : ℝ => C * (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul C
  calc
    _ ≤ ∫ x in sᶜ, C * (1 + x ^ 2)⁻¹ := by
      apply norm_integral_le_of_norm_le hC.integrableOn
      rw [ae_restrict_iff' hs.compl]
      exact Filter.Eventually.of_forall fun x hx => by
        have hsq : R ^ 2 ≤ x ^ 2 := by
          simp only [s, Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with hx | hx
          · nlinarith [mul_nonneg (show 0 ≤ -x - R by linarith) (show 0 ≤ -x + R by linarith)]
          · nlinarith [mul_nonneg (show 0 ≤ x - R by linarith) (show 0 ≤ x + R by linarith)]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [a]; positivity)]
        exact (mul_le_mul_of_nonneg_left (hf x) (by dsimp [a]; positivity)).trans
          (gaussian_real_majorant x γ c R hsq)
    _ ≤ ∫ x : ℝ, C * (1 + x ^ 2)⁻¹ :=
      setIntegral_le_integral hC (Filter.Eventually.of_forall fun _ => by dsimp [C]; positivity)
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq, div_mul_cancel₀ _ Real.pi_ne_zero]

end Qatlib.Papers.LinNonunitary25.MainResults
