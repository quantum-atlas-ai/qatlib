/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Taylor and chord bounds for complex phases

Angles are measured in radians. For finite weighted sums, the triangle inequality gives a
quadratic residual budget. Applying a real linear functional gives the corresponding directional
support bound. Inverting a chord uses a principal arc and a strictly positive radius.
-/

@[expose] public noncomputable section

namespace Qatlib.Foundations.PhaseGeometry.PhaseTaylor

open scoped BigOperators

/-- A unit complex phase specified by an angle in radians. -/
def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

/-- The phase at zero is one. -/
@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

/-- Adding angles multiplies their phases. -/
theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp [phase, mul_add, Complex.exp_add]

/-- Every phase has unit norm. -/
@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

/-- Multiplication by the initial phase preserves chord length. -/
theorem norm_phase_add_sub (s t : ℝ) : ‖phase (s + t) - phase s‖ = ‖phase t - 1‖ := by
  rw [phase_add, ← mul_sub_one, norm_mul, norm_phase, one_mul]

/-- The chord joining two unit phases is bounded by the angular displacement. -/
theorem chord_le_arc (s t : ℝ) : ‖phase t - phase s‖ ≤ |t - s| := by
  have hsum : s + (t - s) = t := by ring
  calc
    ‖phase t - phase s‖ = ‖phase (s + (t - s)) - phase s‖ := by rw [hsum]
    _ = ‖phase (t - s) - 1‖ := norm_phase_add_sub s (t - s)
    _ ≤ |t - s| := by
      simpa [phase, Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t - s))

/-- On a principal arc the chord bounds the angular displacement with factor `π / 2`. -/
theorem arc_le_chord (t : ℝ) (ht : |t| ≤ Real.pi) :
    |t| ≤ (Real.pi / 2) * ‖phase t - 1‖ := by
  have hhalf : |t / 2| ≤ Real.pi / 2 := by
    rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_div_iff_of_pos_right (by norm_num)]
  have hs := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hhalf) Real.pi_pos.le
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    |t| = Real.pi * (2 / Real.pi * |t / 2|) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      field_simp [Real.pi_ne_zero]
    _ ≤ Real.pi * |Real.sin (t / 2)| := hs
    _ = _ := by ring

/-- The tangent approximation to the phase at zero has a global quadratic remainder. -/
theorem norm_phase_taylor_zero (t : ℝ) :
    ‖phase t - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 / 2 := by
  let z : ℂ := Complex.I * (t : ℂ)
  let F : ℝ → ℂ := fun s => Complex.exp (z * (s : ℂ)) - 1 - z * (s : ℂ)
  let f : ℝ → ℂ := fun s => (Complex.exp (z * (s : ℂ)) - 1) * z
  have hderiv (s : ℝ) : HasDerivAt F (f s) s := by
    have hz := (hasDerivAt_id (s : ℂ)).const_mul z
    convert ((hz.cexp.sub_const 1).sub hz).comp_ofReal using 1 <;>
      simp [F, f, id, sub_mul]
  have hf : Continuous f := by unfold f; fun_prop
  have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun s _ => hderiv s) (hf.intervalIntegrable 0 1)
  have hf_bound (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) 1) : ‖f s‖ ≤ s * t ^ 2 := by
    have hnormz : ‖z‖ = |t| := by simp [z, Real.norm_eq_abs]
    have hcast : z * (s : ℂ) = Complex.I * ((t * s : ℝ) : ℂ) := by
      simp [z, Complex.ofReal_mul, mul_assoc]
    rw [show f s = (phase (t * s) - 1) * z by simp [f, phase, hcast], norm_mul, hnormz]
    calc
      ‖phase (t * s) - 1‖ * |t| ≤ |t * s| * |t| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg t)
        simpa using chord_le_arc 0 (t * s)
      _ = s * t ^ 2 := by rw [abs_mul, abs_of_pos hs.1, ← sq_abs t]; ring
  have hg : Continuous (fun s : ℝ => s * t ^ 2) := by fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := f) zero_le_one (Filter.Eventually.of_forall hf_bound) (hg.intervalIntegrable 0 1)
  rw [hintegral, intervalIntegral.integral_mul_const, integral_id] at h
  convert h using 1 <;> simp [F, z, phase, div_eq_mul_inv, mul_comm]

/-- The first-order approximation at any initial angle has the same remainder as at zero. -/
theorem norm_phase_taylor (s t : ℝ) :
    ‖phase (s + t) - phase s - (t : ℝ) • (phase s * Complex.I)‖ ≤ t ^ 2 / 2 := by
  rw [phase_add, Complex.real_smul]
  have heq : phase s * phase t - phase s - (t : ℂ) * (phase s * Complex.I) =
      phase s * (phase t - 1 - Complex.I * (t : ℂ)) := by ring
  rw [heq, norm_mul, norm_phase, one_mul]
  exact norm_phase_taylor_zero t

/-- A constant offset plus a finite weighted sum of phases. -/
def weightedSum {ι : Type*} (S : Finset ι) (c : ℂ) (w : ι → ℂ) (x : ι → ℝ) : ℂ :=
  c + ∑ i ∈ S, w i * phase (x i)

/-- The coefficient of the real perturbation in a single weighted phase. -/
def tangent {ι : Type*} (w : ι → ℂ) (x : ι → ℝ) (i : ι) : ℂ :=
  w i * (phase (x i) * Complex.I)

/-- The sum of the separate second-order remainder budgets. -/
def remainderBudget {ι : Type*} (S : Finset ι) (w : ι → ℂ) (h : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ‖w i‖ * (h i ^ 2 / 2)

/-- The norm error in the affine approximation is bounded by the weighted quadratic budget. -/
theorem weighted_taylor_bound {ι : Type*} (S : Finset ι) (c : ℂ) (w : ι → ℂ) (x h : ι → ℝ) :
    ‖weightedSum S c w (fun i => x i + h i) -
      (weightedSum S c w x + ∑ i ∈ S, h i • tangent w x i)‖ ≤ remainderBudget S w h := by
  have hsum : (∑ i ∈ S, w i * (h i • (phase (x i) * Complex.I))) =
      ∑ i ∈ S, h i • tangent w x i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [tangent, Complex.real_smul]
    ring
  have heq : weightedSum S c w (fun i => x i + h i) -
      (weightedSum S c w x + ∑ i ∈ S, h i • tangent w x i) =
      ∑ i ∈ S, w i * (phase (x i + h i) - phase (x i) - h i • (phase (x i) * Complex.I)) := by
    simp only [weightedSum, mul_sub, Finset.sum_sub_distrib, hsum]
    ring
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_phase_taylor (x i) (h i)) (norm_nonneg _)

/-- An exact perturbed zero forces the linearized residual to fit the quadratic budget. -/
theorem residual_le_of_zero {ι : Type*} (S : Finset ι) (c : ℂ) (w : ι → ℂ) (x h : ι → ℝ)
    (hz : weightedSum S c w (fun i => x i + h i) = 0) :
    ‖weightedSum S c w x + ∑ i ∈ S, h i • tangent w x i‖ ≤ remainderBudget S w h := by
  simpa only [hz, zero_sub, norm_neg] using weighted_taylor_bound S c w x h

/-- The directional support bound combines the residual budget and the tangent box widths. -/
theorem support_le_of_zero {ι : Type*} (S : Finset ι) (c : ℂ) (w : ι → ℂ) (x h r : ι → ℝ)
    (ℓ : ℂ →L[ℝ] ℝ) (hr : ∀ i ∈ S, |h i| ≤ r i)
    (hz : weightedSum S c w (fun i => x i + h i) = 0) :
    |ℓ (weightedSum S c w x)| ≤
      ‖ℓ‖ * remainderBudget S w h + ∑ i ∈ S, r i * |ℓ (tangent w x i)| := by
  let c₀ := weightedSum S c w x
  let u := ∑ i ∈ S, h i • tangent w x i
  have hres : |ℓ (c₀ + u)| ≤ ‖ℓ‖ * remainderBudget S w h := by
    rw [← Real.norm_eq_abs]
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (residual_le_of_zero S c w x h hz) (norm_nonneg ℓ))
  have hu : |ℓ u| ≤ ∑ i ∈ S, r i * |ℓ (tangent w x i)| := by
    simp only [u, map_sum, map_smul, smul_eq_mul, ← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, Real.norm_eq_abs (h i)]
    exact mul_le_mul_of_nonneg_right (hr i hi) (norm_nonneg _)
  calc
    |ℓ c₀| = |ℓ (c₀ + u) - ℓ u| := by rw [map_add, add_sub_cancel_right]
    _ ≤ |ℓ (c₀ + u)| + |ℓ u| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (ℓ (c₀ + u)) (ℓ u)
    _ ≤ _ := add_le_add hres hu

/-- Two points on a positive-radius circle determine a principal rotation with a chord budget. -/
theorem exists_arc_correction (a b : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) :
    ∃ t : ℝ, b = a * phase t ∧ |t| ≤ Real.pi ∧
      |t| ≤ (Real.pi / 2) * (‖b - a‖ / ρ) := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact hρ.ne')
  let q := b / a
  have hq : ‖q‖ = 1 := by simp [q, ha, hb, hρ.ne']
  have hp : phase q.arg = q := by
    simpa [phase, mul_comm Complex.I, hq] using Complex.norm_mul_exp_arg_mul_I q
  refine ⟨q.arg, ?_, Complex.abs_arg_le_pi q, ?_⟩
  · rw [hp, mul_comm a]
    exact (div_mul_cancel₀ b ha0).symm
  · have hchord : ‖phase q.arg - 1‖ = ‖b - a‖ / ρ := by
      rw [hp, show q - 1 = (b - a) / a by rw [sub_div, div_self ha0], norm_div, ha]
    exact (arc_le_chord q.arg (Complex.abs_arg_le_pi q)).trans_eq (by rw [hchord])

end Qatlib.Foundations.PhaseGeometry.PhaseTaylor
