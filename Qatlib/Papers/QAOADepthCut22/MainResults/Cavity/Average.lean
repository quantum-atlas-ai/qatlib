/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Energy
public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Insertion
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Averaging the product on an independent coupling array

Only the marked factor has a norm that grows with the coupling. Its
integrability follows from the second moment of the common law.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open MeasureTheory Definitions Message

variable {n p : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Product law for the independent off-diagonal entries of Eq. (6.1). -/
def couplings (μ : Measure ℝ) (n : ℕ) : Measure (Bond n → ℝ) :=
  Measure.pi (fun _ => μ)

/-- A fixed real phase has modulus one. -/
theorem single_norm (x y : ℝ) : ‖single x y‖ = 1 := by
  rw [single,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

variable (γ : Fin p → ℝ) (z : Fin n → Bits p) (e d : Bond n)

theorem sample_integrable (h₁ : ∫ y, y^2 ∂μ = 1) : Integrable (sample γ z e d) μ := by
  have h : Continuous (single (angle γ z d)) := by unfold single;fun_prop
  unfold sample
  by_cases he : d = e
  · simp only [ite_eq_left he]
    have hy : Integrable (fun y : ℝ => ‖y‖) μ := ((second_moment h₁).integrable
      (by norm_num)).norm
    refine (hy.const_mul (Real.sqrt n)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    simp only [norm_mul,single_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),le_refl]
  · simp only [ite_eq_right he,one_mul]
    exact (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable
      (ae_of_all _ fun y => (single_norm _ _).le)

omit [IsProbabilityMeasure μ] in
/-- The one-dimensional expectation is the rescaled insertion precisely
at the marked pair and the characteristic function elsewhere. -/
theorem sample_average :
    ∫ y, sample γ z e d y ∂μ =
      if d = e then onPair (interaction γ (rescale μ n)) z d
      else onPair (interaction γ (ordinary μ n)) z d := by
  by_cases h : d = e
  · simp only [sample,ite_eq_left h,mul_assoc,integral_const_mul]
    rfl
  · simp only [sample,ite_eq_right h,one_mul]
    exact (charFun_apply_real _).symm

theorem contribution_integrable (β : Fin p → ℝ) (h₁ : ∫ y, y^2 ∂μ = 1) :
    Integrable (contribution β γ z e) (couplings μ n) := by
  unfold contribution couplings
  exact (Integrable.fintype_prod (sample_integrable γ z e · h₁)).const_mul _

theorem contribution_average (β : Fin p → ℝ) :
    ∫ J, contribution β γ z e J ∂couplings μ n =
      (∏ i, f β (z i)) * onPair rootSpin z e *
        markedWeight (interaction γ (ordinary μ n)) (interaction γ (rescale μ n)) z e := by
  unfold contribution couplings
  rw [integral_const_mul,integral_fintype_prod_eq_prod (E := fun _ : Bond n => ℝ)
    (sample γ z e)]
  simp only [sample_average,markedWeight]

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
