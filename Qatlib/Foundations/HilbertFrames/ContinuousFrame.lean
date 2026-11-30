/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Ring

/-!
# Bounded Bochner frame operators

A real Hilbert-space family that is almost everywhere strongly measurable and
has integrable squared norm defines a bounded synthesis-after-analysis
operator. Its bilinear form is symmetric and its quadratic form is
nonnegative. A Dirac measure at a single unit-vector atom gives
reconstruction and Parseval on the span of the atom. The high-frequency
resolution of identity for a continuous curvelet kernel remains open.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace Qatlib.Foundations.HilbertFrames

variable {I H : Type*} [MeasurableSpace I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The contribution of one frame vector to synthesis after analysis. -/
def frameTerm (v x : H) : H := ⟪v, x⟫_ℝ • v

/-- The frame term is bounded by the input norm times the frame vector's squared norm. -/
theorem norm_frameTerm_le (v x : H) : ‖frameTerm v x‖ ≤ ‖x‖ * ‖v‖ ^ 2 := by
  unfold frameTerm
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (‖v‖ * ‖x‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (norm_nonneg v)
    _ = ‖x‖ * ‖v‖ ^ 2 := by ring

/-- Finite frame energy gives integrability of the vector-valued synthesis integrand. -/
theorem integrable_frameTerm (μ : Measure I) (v : I → H) (hv : AEStronglyMeasurable v μ)
    (he : Integrable (fun i => ‖v i‖ ^ 2) μ) (x : H) :
    Integrable (fun i => frameTerm (v i) x) μ :=
  (he.const_mul ‖x‖).mono'
    ((AEStronglyMeasurable.inner hv aestronglyMeasurable_const).smul hv)
    (Filter.Eventually.of_forall fun i => norm_frameTerm_le (v i) x)

variable [CompleteSpace H]

/-- The linear operator integrating the synthesis-after-analysis terms. -/
noncomputable def bochnerFrameLinearMap (μ : Measure I) (v : I → H)
    (h : ∀ x, Integrable (fun i => frameTerm (v i) x) μ) : H →ₗ[ℝ] H where
  toFun x := ∫ i, frameTerm (v i) x ∂μ
  map_add' x y := by
    simp only [frameTerm, inner_add_right, add_smul]
    exact integral_add (h x) (h y)
  map_smul' c x := by
    simp only [frameTerm, real_inner_smul_right, mul_smul, RingHom.id_apply, integral_smul]

omit [CompleteSpace H] in
/-- The integrated frame terms have the energy integral as a uniform operator bound. -/
theorem norm_bochnerFrameLinearMap_apply_le (μ : Measure I) (v : I → H)
    (hv : AEStronglyMeasurable v μ) (he : Integrable (fun i => ‖v i‖ ^ 2) μ) (x : H) :
    ‖bochnerFrameLinearMap μ v (integrable_frameTerm μ v hv he) x‖ ≤
      (∫ i, ‖v i‖ ^ 2 ∂μ) * ‖x‖ := by
  change ‖∫ i, frameTerm (v i) x ∂μ‖ ≤ _
  have hterm := integrable_frameTerm μ v hv he x
  calc
    _ ≤ ∫ i, ‖frameTerm (v i) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ i, ‖x‖ * ‖v i‖ ^ 2 ∂μ :=
      integral_mono hterm.norm (he.const_mul ‖x‖) fun i => norm_frameTerm_le (v i) x
    _ = _ := by rw [integral_const_mul, mul_comm]

/-- The continuous frame operator for a family of finite integrated squared norm. -/
noncomputable def finiteEnergyFrameOperator (μ : Measure I) (v : I → H)
    (hv : AEStronglyMeasurable v μ) (he : Integrable (fun i => ‖v i‖ ^ 2) μ) : H →L[ℝ] H :=
  (bochnerFrameLinearMap μ v (integrable_frameTerm μ v hv he)).mkContinuous _
    (norm_bochnerFrameLinearMap_apply_le μ v hv he)

/-- The bilinear form of the Bochner operator is the integrated coefficient product. -/
theorem inner_bochnerFrameLinearMap (μ : Measure I) (v : I → H)
    (h : ∀ x, Integrable (fun i => frameTerm (v i) x) μ) (x y : H) :
    ⟪y, bochnerFrameLinearMap μ v h x⟫_ℝ =
      ∫ i, ⟪v i, x⟫_ℝ * ⟪v i, y⟫_ℝ ∂μ := by
  change ⟪y, ∫ i, frameTerm (v i) x ∂μ⟫_ℝ = _
  rw [← integral_inner (h x) y]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun i => by
    change ⟪y, ⟪v i, x⟫_ℝ • v i⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_comm (v i) y]

/-- The real Bochner frame operator is symmetric. -/
theorem bochnerFrameLinearMap_symmetric (μ : Measure I) (v : I → H)
    (h : ∀ x, Integrable (fun i => frameTerm (v i) x) μ) (x y : H) :
    ⟪y, bochnerFrameLinearMap μ v h x⟫_ℝ = ⟪x, bochnerFrameLinearMap μ v h y⟫_ℝ := by
  rw [inner_bochnerFrameLinearMap, inner_bochnerFrameLinearMap]
  simp only [mul_comm]

/-- The quadratic form is nonnegative because it integrates a squared coefficient. -/
theorem bochnerFrameLinearMap_nonneg (μ : Measure I) (v : I → H)
    (h : ∀ x, Integrable (fun i => frameTerm (v i) x) μ) (x : H) :
    0 ≤ ⟪x, bochnerFrameLinearMap μ v h x⟫_ℝ := by
  rw [inner_bochnerFrameLinearMap]
  exact integral_nonneg fun _ => mul_self_nonneg _

/-- A single unit-vector atom reconstructs every scalar multiple of that vector. -/
theorem unit_frame_dirac_reconstruct [MeasurableSingletonClass I]
    (i : I) (u : H) (hu : ‖u‖ = 1) (a : ℝ) :
    ∫ _j : I, frameTerm u (a • u) ∂Measure.dirac i = a • u := by
  rw [integral_dirac, frameTerm, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  simp

omit [CompleteSpace H] in
/-- The single-atom coefficient energy is exactly Parseval on the vector span. -/
theorem unit_frame_dirac_parseval [MeasurableSingletonClass I]
    (i : I) (u : H) (hu : ‖u‖ = 1) (a : ℝ) :
    ∫ _j : I, ⟪u, a • u⟫_ℝ ^ 2 ∂Measure.dirac i = ‖a • u‖ ^ 2 := by
  rw [integral_dirac, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, hu]
  simp [Real.norm_eq_abs, sq_abs]

end Qatlib.Foundations.HilbertFrames
