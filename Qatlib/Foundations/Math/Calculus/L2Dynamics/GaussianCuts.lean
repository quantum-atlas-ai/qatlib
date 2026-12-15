/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian cutoff resources and postselection

The squeezed wavefunction has unit norm in real `L²`. A finite Gaussian cutoff
integral produces a regularized reciprocal. Scaling the response on a finite
spectrum gives a diagonal acceptance operation, with a complementary rejection
operation and an explicit probability bound for normalized inputs.
-/

@[expose] public noncomputable section

namespace Qatlib.Foundations.L2Dynamics.GaussianCuts

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- A real centered squeezed Gaussian with inverse squared width `b`. -/
def squeezedWave (b x : ℝ) : ℝ :=
  (√(√(Real.pi / b)))⁻¹ * Real.exp (-(b * x ^ 2) / 2)

/-- The probability density of the normalized wavefunction is a Gaussian times its normalizer. -/
theorem squeezedWave_sq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    squeezedWave b x ^ 2 = (√(Real.pi / b))⁻¹ * Real.exp (-b * x ^ 2) := by
  have he : Real.exp (-(b * x ^ 2) / 2) ^ 2 = Real.exp (-b * x ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [squeezedWave, mul_pow, inv_pow, Real.sq_sqrt (by positivity), he]

/-- Squared amplitudes integrate to one for every positive inverse squared width. -/
theorem integral_squeezedWave_sq {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, squeezedWave b x ^ 2) = 1 := by
  simp_rw [squeezedWave_sq hb]
  rw [integral_const_mul, integral_gaussian, inv_mul_cancel₀]
  positivity

/-- The squeezed Gaussian defines a vector in `L²`. -/
theorem memLp_squeezedWave {b : ℝ} (hb : 0 < b) :
    MemLp (squeezedWave b) 2 volume := by
  have hm : Continuous (squeezedWave b) := by
    unfold squeezedWave
    fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp_rw [squeezedWave_sq hb]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- The normalized squeezed resource as a Lebesgue `L²` vector. -/
def squeezedResource (b : ℝ) (hb : 0 < b) : Lp ℝ 2 (volume : Measure ℝ) :=
  MemLp.toLp _ (memLp_squeezedWave hb)

/-- The squeezed resource has Hilbert norm one. -/
theorem norm_squeezedResource (b : ℝ) (hb : 0 < b) : ‖squeezedResource b hb‖ = 1 := by
  have hcoe : ⇑(squeezedResource b hb) =ᵐ[volume] squeezedWave b :=
    MemLp.coeFn_toLp (memLp_squeezedWave hb)
  have hsq : ‖squeezedResource b hb‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    calc
      _ = ∫ x : ℝ, squeezedWave b x ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hcoe] with x hx
        rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      _ = 1 := integral_squeezedWave_sq hb
  have h := (sq_eq_sq_iff_eq_or_eq_neg).mp (hsq.trans (by norm_num : (1 : ℝ) = 1 ^ 2))
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg (squeezedResource b hb)]

/-- The Gaussian cutoff integral for a spectral value `a`, regularizer `r`, and cutoff `L`. -/
def inverseKernel (r L a : ℝ) : ℝ :=
  ∫ t : ℝ in 0..L, 2 * a * t * Real.exp (-(a ^ 2 + r) * t ^ 2)

/-- The cutoff kernel is a truncated first moment of the normalized squeezed density. -/
theorem inverseKernel_eq_squeezed_moment (r L a : ℝ) (hq : 0 < a ^ 2 + r) :
    inverseKernel r L a = √(Real.pi / (a ^ 2 + r)) *
      (∫ t : ℝ in 0..L, 2 * a * t * squeezedWave (a ^ 2 + r) t ^ 2) := by
  rw [inverseKernel, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [squeezedWave_sq hq]
  have hne : √(Real.pi / (a ^ 2 + r)) ≠ 0 := by positivity
  field_simp

/-- Evaluating the finite Gaussian integral gives the regularized inverse response. -/
theorem inverseKernel_eq (r L a : ℝ) (hd : a ^ 2 + r ≠ 0) :
    inverseKernel r L a =
      a * (1 - Real.exp (-(a ^ 2 + r) * L ^ 2)) / (a ^ 2 + r) := by
  let q := a ^ 2 + r
  let primitive := fun t : ℝ => -(a / q) * Real.exp (-q * t ^ 2)
  have hd' : q ≠ 0 := hd
  have hderiv (t : ℝ) :
      HasDerivAt primitive (2 * a * t * Real.exp (-q * t ^ 2)) t := by
    have ht := (((hasDerivAt_id t).pow 2).const_mul (-q)).exp.const_mul (-(a / q))
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at ht
    convert ht using 1
    field_simp [hd']
  rw [inverseKernel, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive)
    (fun t _ => hderiv t)
    ((show Continuous (fun t : ℝ => 2 * a * t * Real.exp (-q * t ^ 2)) by fun_prop).intervalIntegrable 0 L)]
  simp [primitive, q]
  ring

/-- On a positive spectral value, the finite kernel lies between zero and the reciprocal. -/
theorem inverseKernel_bounds {r L a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    0 ≤ inverseKernel r L a ∧ inverseKernel r L a ≤ 1 / a := by
  have hq : 0 < a ^ 2 + r := by positivity
  have he : Real.exp (-(a ^ 2 + r) * L ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  rw [inverseKernel_eq r L a hq.ne']
  constructor
  · exact div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr he)) hq.le
  · apply (div_le_div_iff₀ hq ha).2
    have := mul_nonneg (sq_nonneg a) (Real.exp_nonneg (-(a ^ 2 + r) * L ^ 2))
    nlinarith

/-- A positive finite spectral window and a nonzero cutoff give a uniform positive response. -/
theorem inverseKernel_window {r L lo hi a : ℝ} (hr : 0 ≤ r) (hL : L ≠ 0)
    (hlo : 0 < lo) (ha : lo ≤ a) (hb : a ≤ hi) :
    0 < lo * (1 - Real.exp (-(lo ^ 2 + r) * L ^ 2)) / (hi ^ 2 + r) ∧
    lo * (1 - Real.exp (-(lo ^ 2 + r) * L ^ 2)) / (hi ^ 2 + r) ≤ inverseKernel r L a := by
  have hp := hlo.trans_le ha
  have hu := hp.trans_le hb
  have hpos : 0 < 1 - Real.exp (-(lo ^ 2 + r) * L ^ 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (sq_pos_of_ne_zero hL)))
  have he : Real.exp (-(a ^ 2 + r) * L ^ 2) ≤ Real.exp (-(lo ^ 2 + r) * L ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ hlo.le ha 2]) (sq_nonneg _)
  refine ⟨by positivity, ?_⟩
  rw [inverseKernel_eq r L a (by positivity)]
  have hn := sub_le_sub_left he 1
  have hnum := mul_le_mul ha hn hpos.le hp.le
  have hden : a ^ 2 + r ≤ hi ^ 2 + r := by gcongr
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (mul_nonneg hp.le (hpos.le.trans hn)) (by positivity) hden)

/-- The finite-cutoff inverse defect separates the regularizer and the Gaussian tail. -/
theorem inverseKernel_defect {r L a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    1 / a - inverseKernel r L a =
      (r + a ^ 2 * Real.exp (-(a ^ 2 + r) * L ^ 2)) / (a * (a ^ 2 + r)) := by
  have hq : 0 < a ^ 2 + r := by positivity
  rw [inverseKernel_eq r L a hq.ne']
  field_simp
  ring

/-- A finite two-outcome response, with the rejection coefficient chosen by completeness. -/
def outcomeCoefficient (accepted : ℝ) (outcome : Bool) : ℝ :=
  if outcome then accepted else √(1 - accepted ^ 2)

/-- The two response squares sum to one for a contraction. -/
theorem outcomeCoefficient_complete {accepted : ℝ} (h : |accepted| ≤ 1) :
    outcomeCoefficient accepted true ^ 2 + outcomeCoefficient accepted false ^ 2 = 1 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg accepted) h 2
  rw [sq_abs, one_pow] at hsq
  simp only [outcomeCoefficient, Bool.false_eq_true, ite_false, ite_true,
    Real.sq_sqrt (sub_nonneg.mpr hsq), add_sub_cancel]

/-- The diagonal Kraus map for one finite measurement outcome. -/
def outcomeMap {ι : Type*} (accepted : ι → ℝ) (outcome : Bool) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun ψ i := (outcomeCoefficient (accepted i) outcome : ℂ) * ψ i
  map_add' ψ φ := by funext i; exact mul_add _ _ _
  map_smul' c ψ := by funext i; exact mul_left_comm _ _ _

/-- Squared Euclidean mass of a spectral amplitude vector. -/
def inputMass {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ := ∑ i, ‖ψ i‖ ^ 2

/-- An outcome mass is the sum of the response-square weighted spectral input masses. -/
theorem outcomeMass_eq {ι : Type*} [Fintype ι] (accepted : ι → ℝ) (outcome : Bool)
    (ψ : ι → ℂ) :
    inputMass (outcomeMap accepted outcome ψ) =
      ∑ i, outcomeCoefficient (accepted i) outcome ^ 2 * ‖ψ i‖ ^ 2 := by
  unfold inputMass
  apply Finset.sum_congr rfl
  intro i _
  change ‖(outcomeCoefficient (accepted i) outcome : ℂ) * ψ i‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The finite Gaussian acceptance and rejection maps preserve total mass. -/
theorem instrument_complete {ι : Type*} [Fintype ι] (accepted : ι → ℝ) (ψ : ι → ℂ)
    (h : ∀ i, |accepted i| ≤ 1) :
    inputMass (outcomeMap accepted true ψ) + inputMass (outcomeMap accepted false ψ) =
      inputMass ψ := by
  rw [outcomeMass_eq, outcomeMass_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, outcomeCoefficient_complete (h i), one_mul]

/-- A scaled Gaussian reciprocal response defines a valid finite instrument on a positive
spectral window, with a uniform strictly positive success probability on unit inputs. -/
theorem inverse_postselection {ι : Type*} [Fintype ι] [Nonempty ι] (eigenvalue : ι → ℝ) (ψ : ι → ℂ)
    {r L lo hi scale : ℝ} (hr : 0 ≤ r) (hL : L ≠ 0) (hscale : 0 < scale)
    (hs : scale ≤ lo) (hwindow : ∀ i, lo ≤ eigenvalue i ∧ eigenvalue i ≤ hi)
    (hψ : inputMass ψ = 1) :
    let accepted := fun i => scale * inverseKernel r L (eigenvalue i)
    let success := inputMass (outcomeMap accepted true ψ)
    let lower := lo * (1 - Real.exp (-(lo ^ 2 + r) * L ^ 2)) / (hi ^ 2 + r)
    (∀ i, |accepted i| ≤ 1) ∧ 0 < success ∧ (scale * lower) ^ 2 ≤ success ∧ success ≤ 1 := by
  dsimp only
  let accepted := fun i => scale * inverseKernel r L (eigenvalue i)
  let lower := lo * (1 - Real.exp (-(lo ^ 2 + r) * L ^ 2)) / (hi ^ 2 + r)
  have hlo := hscale.trans_le hs
  have hbound (i : ι) : |accepted i| ≤ 1 := by
    have hp := hlo.trans_le (hwindow i).1
    obtain ⟨hn, hu⟩ := inverseKernel_bounds (L := L) hr hp
    rw [show accepted i = scale * inverseKernel r L (eigenvalue i) from rfl,
      abs_of_nonneg (mul_nonneg hscale.le hn)]
    calc
      _ ≤ scale * (1 / eigenvalue i) := mul_le_mul_of_nonneg_left hu hscale.le
      _ ≤ 1 := by rw [mul_one_div, div_le_iff₀ hp, one_mul]; exact hs.trans (hwindow i).1
  have hlow : 0 < lower := by
    let ⟨i⟩ := ‹Nonempty ι›
    exact (inverseKernel_window hr hL hlo (hwindow i).1 (hwindow i).2).1
  have hsuc : (scale * lower) ^ 2 ≤ inputMass (outcomeMap accepted true ψ) := by
    rw [outcomeMass_eq, ← mul_one ((scale * lower) ^ 2), ← hψ, inputMass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [outcomeCoefficient, ite_true]
    have hi := (inverseKernel_window hr hL hlo (hwindow i).1 (hwindow i).2).2
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hscale.le hlow.le)
        (mul_le_mul_of_nonneg_left hi hscale.le) 2) (sq_nonneg _)
  have htotal := instrument_complete accepted ψ hbound
  rw [hψ] at htotal
  have hrejected : 0 ≤ inputMass (outcomeMap accepted false ψ) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨hbound, (sq_pos_of_pos (mul_pos hscale hlow)).trans_le hsuc, hsuc, by linarith⟩

end Qatlib.Foundations.L2Dynamics.GaussianCuts
