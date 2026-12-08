/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
# Concentration of a sum of independent complex observations

Under an arbitrary probability law, complex observations in the closed unit
disk have a Hoeffding bound obtained by applying the real inequality to both
coordinates. Independence is required between observations; the two coordinates
of one observation can have any joint law.
-/

public section

namespace Qatlib.Foundations.ProbabilityCore

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The two-sided tail of a centered sum of independent observations in [-1,1]. -/
private theorem real_centered_tail {n : ℕ} (x : Fin n → Ω → ℝ)
    (hm : ∀ i, Measurable (x i)) (hi : iIndepFun x μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, |x i ω| ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, (x i ω - ∫ v, x i v ∂μ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * n)) := by
  let y (i : Fin n) (ω : Ω) := x i ω - ∫ v, x i v ∂μ
  have hind : iIndepFun y μ :=
    hi.comp (fun i v => v - ∫ u, x i u ∂μ) (fun _ => measurable_id.sub_const _)
  have hsg (i : Fin n) : HasSubgaussianMGF (y i) 1 μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable
      (a := -1) (b := 1) ((hb i).mono (fun ω hω => abs_le.mp hω))
    convert h using 1
    norm_num
  let s (ω : Ω) := ∑ i, y i ω
  have hsum : HasSubgaussianMGF s (n : ℝ≥0) μ := by
    simpa [s] using HasSubgaussianMGF.sum_of_iIndepFun hind
      (s := Finset.univ) (c := fun _ => 1) (fun i _ => hsg i)
  have plus := hsum.measure_ge_le ht
  have minus := hsum.neg.measure_ge_le ht
  change μ.real {ω | t ≤ |s ω|} ≤ _
  calc
    _ ≤ μ.real ({ω | t ≤ s ω} ∪ {ω | t ≤ -s ω}) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω h
      change t ≤ |s ω| at h
      change t ≤ s ω ∨ t ≤ -s ω
      rcases le_abs'.mp h with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
    _ ≤ μ.real {ω | t ≤ s ω} + μ.real {ω | t ≤ -s ω} := measureReal_union_le _ _
    _ ≤ _ := by
      simp only [Pi.neg_apply, NNReal.coe_natCast] at minus plus
      linarith

/-- For independent complex observations of norm at most one, the probability
that their centered sum has norm at least t is at most 4 exp(−t²/(8n)). -/
theorem complex_centered_sum_tail {n : ℕ} (x : Fin n → Ω → ℂ)
    (hm : ∀ i, Measurable (x i)) (hi : iIndepFun x μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖x i ω‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i, (x i ω - ∫ v, x i v ∂μ)‖} ≤
      4 * Real.exp (-t ^ 2 / (8 * n)) := by
  have hx (i : Fin n) : Integrable (x i) μ :=
    Integrable.of_bound (hm i).aestronglyMeasurable 1 (hb i)
  let s (ω : Ω) := ∑ i, (x i ω - ∫ v, x i v ∂μ)
  have hre := real_centered_tail (fun i v => (x i v).re)
    (fun i => Complex.measurable_re.comp (hm i))
    (hi.comp (fun _ => Complex.re) (fun _ => Complex.measurable_re))
    (fun i => (hb i).mono (fun ω h => (Complex.abs_re_le_norm _).trans h))
    (t/2) (by positivity)
  have him := real_centered_tail (fun i v => (x i v).im)
    (fun i => Complex.measurable_im.comp (hm i))
    (hi.comp (fun _ => Complex.im) (fun _ => Complex.measurable_im))
    (fun i => (hb i).mono (fun ω h => (Complex.abs_im_le_norm _).trans h))
    (t/2) (by positivity)
  have hsplit : {ω | t ≤ ‖s ω‖} ⊆ {ω | t/2 ≤ |(s ω).re|} ∪ {ω | t/2 ≤ |(s ω).im|} := by
    intro ω h
    have hω : t ≤ |(s ω).re| + |(s ω).im| := h.trans (Complex.norm_le_abs_re_add_abs_im _)
    change t/2 ≤ |(s ω).re| ∨ t/2 ≤ |(s ω).im|
    by_contra! hbad
    linarith [hbad.1, hbad.2]
  have er (i : Fin n) : (∫ v, (x i v).re ∂μ) = (∫ v, x i v ∂μ).re := integral_re (hx i)
  have ei (i : Fin n) : (∫ v, (x i v).im ∂μ) = (∫ v, x i v ∂μ).im := integral_im (hx i)
  have hre' : μ.real {ω | t/2 ≤ |(s ω).re|} ≤ 2 * Real.exp (-(t/2)^2 / (2*n)) := by
    simpa only [s, Complex.re_sum, Complex.sub_re, er] using hre
  have him' : μ.real {ω | t/2 ≤ |(s ω).im|} ≤ 2 * Real.exp (-(t/2)^2 / (2*n)) := by
    simpa only [s, Complex.im_sum, Complex.sub_im, ei] using him
  have hscale : -(t/2)^2 / (2 * (n:ℝ)) = -t^2 / (8*n) := by ring
  rw [hscale] at hre' him'
  exact (measureReal_mono hsplit).trans ((measureReal_union_le _ _).trans (by linarith))

end Qatlib.Foundations.ProbabilityCore
