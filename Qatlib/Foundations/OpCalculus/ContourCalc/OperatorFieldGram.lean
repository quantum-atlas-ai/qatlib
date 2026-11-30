/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Operator fields on Hilbert-valued L²

A continuous operator field on a compact measured space acts by pointwise
multiplication on Hilbert-valued L². A continuous family of analysis factors
gives a positive Gram density and compresses every power of a single
multiplier to the corresponding operator-valued moment. Mass normalization is
an integral identity for the supplied factors.
-/

noncomputable section

namespace Qatlib.Foundations.OpCalculus.ContourCalc

open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal InnerProduct

variable {X H K : Type*} [TopologicalSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The pointwise Gram density is positive for every choice of analysis factor. -/
theorem gram_density_positive [CompleteSpace H] [CompleteSpace K]
    (F : C(X, H →L[ℂ] K)) (t : X) : ((F t)† ∘L F t).IsPositive :=
  isPositive_adjoint_comp_self (F t)

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- Pointwise multiplication by an operator field on Hilbert-valued L². -/
def operatorMultiplier (B : C(X, K →L[ℂ] K)) : Lp K 2 μ →L[ℂ] Lp K 2 μ :=
  (ContinuousLinearMap.apply ℂ K).flip.holderL μ ⊤ 2 2
    (ContinuousMap.toLp ⊤ μ ℂ B)

/-- The multiplier applies the field to a representative almost everywhere. -/
theorem operator_multiplier_ae (B : C(X, K →L[ℂ] K)) (f : Lp K 2 μ) :
    operatorMultiplier μ B f =ᵐ[μ] fun t => B t (f t) := by
  let L := (ContinuousLinearMap.apply ℂ K : K →L[ℂ] (K →L[ℂ] K) →L[ℂ] K).flip
  change L.holder 2 (ContinuousMap.toLp ⊤ μ ℂ B) f =ᵐ[μ] _
  filter_upwards [L.coeFn_holder (r := 2) (ContinuousMap.toLp ⊤ μ ℂ B) f,
    ContinuousMap.coeFn_toLp (p := ⊤) (μ := μ) (𝕜 := ℂ) B] with t ht hB
  simpa only [L, flip_apply, apply_apply, hB] using ht

/-- A single pointwise operator-norm bound controls the full L² multiplier norm. -/
theorem operator_multiplier_norm_le (B : C(X, K →L[ℂ] K)) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ t, ‖B t‖ ≤ M) : ‖operatorMultiplier μ B‖ ≤ M := by
  let L := (ContinuousLinearMap.apply ℂ K : K →L[ℂ] (K →L[ℂ] K) →L[ℂ] K).flip
  let v := ContinuousMap.toLp ⊤ μ ℂ B
  have hv : ‖v‖ ≤ M := by
    have hv' : ∀ᵐ t ∂μ, ‖v t‖ ≤ M := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (μ := μ) (𝕜 := ℂ) B] with t ht
      change ‖(ContinuousMap.toLp ⊤ μ ℂ B) t‖ ≤ M
      simpa only [ht] using hB t
    simpa using Lp.norm_le_of_ae_bound (p := ⊤) hM hv'
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro T
    rw [one_mul]
    exact opNorm_le_bound _ (norm_nonneg T) fun y => T.le_opNorm y
  apply opNorm_le_bound _ hM
  intro f
  exact (L.norm_holder_apply_apply_le (r := 2) v f).trans <|
    mul_le_mul_of_nonneg_right
      (by simpa only [one_mul] using
        mul_le_mul hL hv (norm_nonneg v) zero_le_one) (norm_nonneg f)

/-- Powers of one multiplier act by pointwise powers in the same order. -/
theorem operator_multiplier_pow_ae (B : C(X, K →L[ℂ] K)) (n : ℕ) (f : Lp K 2 μ) :
    ((operatorMultiplier μ B)^n) f =ᵐ[μ] fun t => ((B t)^n) (f t) := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun t => by simp
  | succ n ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp]
    filter_upwards [operator_multiplier_ae μ B (((operatorMultiplier μ B)^n) f), ih]
      with t ht hi
    rw [ht, hi, pow_succ', _root_.mul_apply_eq_comp]

/-- An almost everywhere positive operator field induces a positive operator on L². -/
theorem operator_multiplier_positive (B : C(X, K →L[ℂ] K))
    (hB : ∀ᵐ t ∂μ, (B t).IsPositive) : (operatorMultiplier μ B).IsPositive := by
  rw [isPositive_iff_complex]
  intro f
  let q : X → ℂ := fun t => inner ℂ (operatorMultiplier μ B f t) (f t)
  have hq : Integrable q μ := L2.integrable_inner (operatorMultiplier μ B f) f
  have hpos : ∀ᵐ t ∂μ, ((q t).re : ℂ) = q t ∧ 0 ≤ (q t).re := by
    filter_upwards [hB, operator_multiplier_ae μ B f] with t hBt ht
    simpa only [q, ht, RCLike.re_to_complex] using (isPositive_iff_complex (B t)).mp hBt (f t)
  have hreal : (∫ t, (q t).re ∂μ) = (∫ t, q t ∂μ).re := integral_re hq
  rw [L2.inner_def]
  change ((∫ t, q t ∂μ).re : ℂ) = (∫ t, q t ∂μ) ∧ 0 ≤ (∫ t, q t ∂μ).re
  rw [← hreal]
  exact ⟨integral_complex_ofReal.symm.trans (integral_congr_ae (hpos.mono fun _ h => h.1)),
    integral_nonneg_of_ae (hpos.mono fun _ h => h.2)⟩

/-- Evaluate the continuous factor field on a fixed vector. -/
def factorEvaluation (F : C(X, H →L[ℂ] K)) : H →L[ℂ] C(X, K) :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun t => F t x, (ContinuousLinearMap.apply ℂ K x).continuous.comp F.continuous⟩
      map_add' x y := ContinuousMap.ext fun t => (F t).map_add x y
      map_smul' c x := ContinuousMap.ext fun t => (F t).map_smul c x }
    ‖F‖ fun x => by
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg F) (norm_nonneg x))).mpr
      intro t
      exact ((F t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm t) (norm_nonneg x))

/-- Analysis by a continuous field of factors, sending a vector to its image in L². -/
def gramAnalysis (F : C(X, H →L[ℂ] K)) : H →L[ℂ] Lp K 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ) ∘L factorEvaluation F

/-- The analysis vector has the image under the factor as its representative. -/
theorem gram_analysis_ae (F : C(X, H →L[ℂ] K)) (x : H) :
    gramAnalysis μ F x =ᵐ[μ] fun t => F t x :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
    (factorEvaluation F x)

variable [CompleteSpace H] [CompleteSpace K]

/-- Compressing the nth power integrates the corresponding operator-valued Gram moment. -/
theorem gram_power_moment (F : C(X, H →L[ℂ] K)) (B : C(X, K →L[ℂ] K)) (n : ℕ) :
    (gramAnalysis μ F)† ∘L ((operatorMultiplier μ B)^n) ∘L gramAnalysis μ F =
      ∫ t, (F t)† ∘L ((B t)^n) ∘L F t ∂μ := by
  let G : C(X, H →L[ℂ] H) :=
    ⟨fun t => (F t)† ∘L ((B t)^n) ∘L F t,
      (adjoint.continuous.comp F.continuous).clm_comp
        ((B.continuous.pow n).clm_comp F.continuous)⟩
  have hG : Integrable G μ := memLp_one_iff_integrable.mp (G.memLp (p := 1) (μ := μ) ℂ)
  ext1 y
  apply ext_inner_left ℂ
  intro x
  change inner ℂ x (((gramAnalysis μ F)†) (((operatorMultiplier μ B)^n) (gramAnalysis μ F y))) =
    inner ℂ x ((∫ t, G t ∂μ) y)
  rw [adjoint_inner_right, L2.inner_def]
  calc
    _ = ∫ t, inner ℂ x (G t y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [gram_analysis_ae μ F x, gram_analysis_ae μ F y,
        operator_multiplier_pow_ae μ B n (gramAnalysis μ F y)] with t hx hy ht
      rw [hx, ht, hy]
      exact (adjoint_inner_right _ _ _).symm
    _ = _ := ((innerSL ℂ x) ∘L ContinuousLinearMap.apply ℂ H y).integral_comp_comm hG

/-- Identity Gram mass makes analysis isometric, and contractive pointwise symbols give
a single contraction whose powers compress to all the indicated moments. For an almost
everywhere positive symbol, `operator_multiplier_positive` supplies positivity of the same
contraction. -/
theorem normalized_gram_dilation (F : C(X, H →L[ℂ] K)) (B : C(X, K →L[ℂ] K))
    (hMass : (∫ t, (F t)† ∘L F t ∂μ) = 1) (hB : ∀ t, ‖B t‖ ≤ 1) :
    (∀ x, ‖gramAnalysis μ F x‖ = ‖x‖) ∧ ‖operatorMultiplier μ B‖ ≤ 1 ∧
      ∀ n : ℕ, (gramAnalysis μ F)† ∘L ((operatorMultiplier μ B)^n) ∘L gramAnalysis μ F =
        ∫ t, (F t)† ∘L ((B t)^n) ∘L F t ∂μ := by
  refine ⟨?_, operator_multiplier_norm_le μ B zero_le_one hB, gram_power_moment μ F B⟩
  intro x
  have h : (gramAnalysis μ F)† ∘L gramAnalysis μ F = 1 := by
    simpa only [pow_zero, one_def, id_comp, hMass] using gram_power_moment μ F B 0
  have hx := congrArg (fun T : H →L[ℂ] H => RCLike.re (inner ℂ x (T x))) h
  simp only [comp_apply, adjoint_inner_right, one_apply_eq_self, inner_self_eq_norm_sq] at hx
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hx

end Qatlib.Foundations.OpCalculus.ContourCalc
