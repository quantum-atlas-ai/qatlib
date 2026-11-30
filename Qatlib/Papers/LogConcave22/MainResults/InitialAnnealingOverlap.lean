/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The initial Gaussian overlap in log-concave annealing

The first cooling step in Lemma B.6 tilts a Gaussian by the target
potential. A nonnegative quadratic upper bound on the potential
controls the numerator and denominator of the overlap by Gaussian
integrals.

## References

* [LogConcave22]
-/

@[expose] public section

open MeasureTheory

namespace Qatlib.Papers.LogConcave22

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The unnormalized Gaussian-tempered density with quadratic precision `a`. -/
noncomputable def temperedWeight (a : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  Real.exp (-f x - a * ‖x‖ ^ 2)

/-- The normalizing integral of the Gaussian-tempered density. -/
noncomputable def temperedMass (a : ℝ) (f : V → ℝ) : ℝ :=
  ∫ x, temperedWeight a f x

/-- The nonnegative square-root amplitude of the normalized tempered density. -/
noncomputable def temperedAmplitude (a : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  Real.sqrt (temperedWeight a f x) / Real.sqrt (temperedMass a f)

/-- The overlap between the initial Gaussian qsample and its first tilted qsample. -/
noncomputable def initialAnnealingOverlap (a : ℝ) (f : V → ℝ) : ℝ :=
  ∫ x, temperedAmplitude a (fun _ => 0) x * temperedAmplitude a f x

private theorem gaussian_eq (a : ℝ) (ha : 0 < a) :
    temperedMass (V := V) a (fun _ => 0) = (Real.pi / a) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  simpa only [temperedMass, temperedWeight, neg_zero, zero_sub, neg_mul] using
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) ha

private theorem tempered_integrable (a : ℝ) (ha : 0 < a) (f : V → ℝ) (hf : Continuous f)
    (hnonneg : ∀ x, 0 ≤ f x) : Integrable (temperedWeight a f) := by
  have hc := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
    (b := (a : ℂ)) (by simpa using ha) 0 0).re
  have hg : Integrable (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) := by
    simpa [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp] using hc
  apply hg.mono' (Real.continuous_exp.comp
    (hf.neg.sub ((continuous_norm.pow 2).const_mul a))).aestronglyMeasurable
  filter_upwards with x
  change ‖Real.exp (-f x - a * ‖x‖ ^ 2)‖ ≤ Real.exp (-a * ‖x‖ ^ 2)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith only [hnonneg x])

private theorem overlap_eq_ratio (a : ℝ) (f : V → ℝ) :
    initialAnnealingOverlap a f =
      temperedMass a (fun x => f x / 2) /
        (Real.sqrt (temperedMass (V := V) a (fun _ => 0)) * Real.sqrt (temperedMass a f)) := by
  have hAmp (g : V → ℝ) (x : V) :
      Real.sqrt (temperedWeight a g x) = Real.exp ((-g x - a * ‖x‖ ^ 2) / 2) :=
    (Real.exp_half _).symm
  unfold initialAnnealingOverlap temperedAmplitude
  simp_rw [hAmp, div_mul_div_comm, ← Real.exp_add]
  rw [MeasureTheory.integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [temperedWeight, neg_zero, zero_sub]
  congr 1
  ring

/-- The initial overlap in (B.39), where `a = 1/(2σ²)`. All Gaussian
and tilted masses come from the actual integrals on the input Euclidean
space. -/
theorem initialAnnealingOverlap_lower (a L : ℝ) (ha : 0 < a) (hL : 0 ≤ L)
    (f : V → ℝ) (hf : Continuous f)
    (hnonneg : ∀ x, 0 ≤ f x) (hquad : ∀ x, f x ≤ (L / 2) * ‖x‖ ^ 2) :
    Real.exp (-(Module.finrank ℝ V : ℝ) * L / (8 * a)) ≤ initialAnnealingOverlap a f := by
  let G (b : ℝ) := temperedMass (V := V) b (fun _ => 0)
  have hG (b : ℝ) (hb : 0 < b) : Integrable (temperedWeight (V := V) b (fun _ => 0)) :=
    tempered_integrable b hb _ continuous_const (fun _ => le_rfl)
  have hGpos (b : ℝ) (hb : 0 < b) : 0 < G b := by
    change 0 < temperedMass (V := V) b (fun _ => 0)
    rw [gaussian_eq b hb]
    positivity
  have hmass := tempered_integrable a ha f hf hnonneg
  have hmass_le : temperedMass a f ≤ G a := by
    apply integral_mono hmass (hG a ha)
    intro x
    unfold temperedWeight
    exact Real.exp_le_exp.mpr (by linarith only [hnonneg x])
  have hmass_pos : 0 < temperedMass a f := by
    refine (hGpos (a + L / 2) (by positivity)).trans_le ?_
    apply integral_mono (hG _ (by positivity)) hmass
    intro x
    unfold temperedWeight
    apply Real.exp_le_exp.mpr
    linarith only [hquad x]
  have hnum : G (a + L / 4) ≤ temperedMass a (fun x => f x / 2) := by
    apply integral_mono (hG _ (by positivity))
      (tempered_integrable a ha _ (hf.div_const 2) (fun x => div_nonneg (hnonneg x) two_pos.le))
    intro x
    unfold temperedWeight
    apply Real.exp_le_exp.mpr
    linarith only [hquad x]
  have hratio :
      G (a + L / 4) / G a =
        Real.exp (-Real.log (1 + L / (4 * a)) * ((Module.finrank ℝ V : ℝ) / 2)) := by
    dsimp only [G]
    rw [gaussian_eq _ (by positivity), gaussian_eq _ ha,
      Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity), ← Real.exp_sub]
    congr 1
    rw [← sub_mul, ← Real.log_div (by positivity) (by positivity)]
    have h : (Real.pi / (a + L / 4)) / (Real.pi / a) = (1 + L / (4 * a))⁻¹ := by
      field_simp [ne_of_gt ha, ne_of_gt Real.pi_pos]
    rw [h, Real.log_inv]
  have hden_pos : 0 < Real.sqrt (G a) * Real.sqrt (temperedMass a f) :=
    mul_pos (Real.sqrt_pos.2 (hGpos a ha)) (Real.sqrt_pos.2 hmass_pos)
  have hden_le : Real.sqrt (G a) * Real.sqrt (temperedMass a f) ≤ G a := by
    calc
      _ ≤ Real.sqrt (G a) * Real.sqrt (G a) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass_le) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (hGpos a ha).le
  calc
    _ ≤ G (a + L / 4) / G a := by
      rw [hratio]
      apply Real.exp_le_exp.mpr
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + L / (4 * a) by positivity)
      have hlog' : Real.log (1 + L / (4 * a)) ≤ L / (4 * a) := by linarith only [hlog]
      have hmul := mul_le_mul_of_nonneg_right hlog'
        (show 0 ≤ (Module.finrank ℝ V : ℝ) / 2 by positivity)
      calc
        _ = -((L / (4 * a)) * ((Module.finrank ℝ V : ℝ) / 2)) := by ring
        _ ≤ -(Real.log (1 + L / (4 * a)) * ((Module.finrank ℝ V : ℝ) / 2)) := neg_le_neg hmul
        _ = _ := by ring
    _ ≤ initialAnnealingOverlap a f := by
      rw [overlap_eq_ratio]
      exact (div_le_div_of_nonneg_right hnum (hGpos a ha).le).trans
        (div_le_div_of_nonneg_left ((hGpos _ (by positivity)).le.trans hnum) hden_pos hden_le)

end Qatlib.Papers.LogConcave22
