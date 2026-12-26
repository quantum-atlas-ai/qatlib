/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.RankOneTraceNormBound
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws

@[expose] public section

/-!
# Trace distance after selecting a pure branch

For pure outputs a vector approximation before conditioning controls
the trace distance of the two normalized branches. The denominator can
use the length of the reference vector, even if the actual success
probability is smaller.
-/

set_option autoImplicit false
noncomputable section
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

namespace Qatlib.Concepts.MixedFidelity.FidelityMetric

/-- For normalized pure vectors, half the trace norm of their outer-product difference is at
most the square root of one minus the square of the real part of their inner product. -/
theorem pure_trace_distance_le_re_inner {I : Type} [Fintype I] [DecidableEq I]
    (u v : QState I) (hu : Normalized u) (hv : Normalized v) :
    (outerProduct u - outerProduct v).traceNorm / 2 ≤
      Real.sqrt (1 - (Qatlib.Foundations.PureStateMath.Inner u v).re ^ 2) := by
  have huN : (∑ i, Complex.normSq (u i)) = 1 := by
    simpa only [Complex.normSq_eq_norm_sq, Normalized] using hu
  have hvN : (∑ i, Complex.normSq (v i)) = 1 := by
    simpa only [Complex.normSq_eq_norm_sq, Normalized] using hv
  have hcross (i : I) : (u i * (starRingEnd ℂ) (v i)).re =
      ((starRingEnd ℂ) (u i) * v i).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hplus : (∑ i, Complex.normSq ((u + v) i)) = 2 + 2 * (Qatlib.Foundations.PureStateMath.Inner u v).re := by
    simp only [Pi.add_apply, Complex.normSq_add]
    simp_rw [hcross]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      huN, hvN, ← Complex.re_sum, ← inner_apply]
    ring
  have hminus : (∑ i, Complex.normSq ((u - v) i)) = 2 - 2 * (Qatlib.Foundations.PureStateMath.Inner u v).re := by
    simp only [Pi.sub_apply, Complex.normSq_sub]
    simp_rw [hcross]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      huN, hvN, ← Complex.re_sum, ← inner_apply]
    ring
  let A := Matrix.vecMulVec (u + v) (star (u - v))
  let B := Matrix.vecMulVec (u - v) (star (u + v))
  have hAB : outerProduct u - outerProduct v = (1 / 2 : ℂ) • (A + B) := by
    ext i j
    simp only [A, B, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      outerProduct_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply,
      Pi.star_apply, star_sub, star_add, smul_eq_mul, Complex.star_def]
    ring
  have hA := traceNorm_rankOne_le (u + v) (u - v)
  have hB := traceNorm_rankOne_le (u - v) (u + v)
  rw [hplus, hminus] at hA
  rw [hplus, hminus, mul_comm (2 - _)] at hB
  have ht := Matrix.traceNorm_add_le A B
  have htr : (outerProduct u - outerProduct v).traceNorm ≤
      Real.sqrt ((2 + 2 * (Qatlib.Foundations.PureStateMath.Inner u v).re) * (2 - 2 * (Qatlib.Foundations.PureStateMath.Inner u v).re)) := by
    rw [hAB, Matrix.traceNorm_smul]
    norm_num
    change (1 / 2 : ℝ) * (A + B).traceNorm ≤ _
    change A.traceNorm ≤ _ at hA
    change B.traceNorm ≤ _ at hB
    linarith
  have hprod : (2 + 2 * (Qatlib.Foundations.PureStateMath.Inner u v).re) * (2 - 2 * (Qatlib.Foundations.PureStateMath.Inner u v).re) =
      4 * (1 - (Qatlib.Foundations.PureStateMath.Inner u v).re ^ 2) := by ring
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hprod, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at htr
  norm_num [h4] at htr
  linarith

variable {I : Type} [Fintype I]

/-- For a fixed unit vector `v`, changing its length cannot remove
the component of `a • u` transverse to its real span. -/
theorem scaled_pure_residual (u v : QState I) (hu : Normalized u) (hv : Normalized v)
    (a b : ℝ) :
    let c := (Qatlib.Foundations.PureStateMath.Inner u v).re
    (∑ i, ‖(a:ℂ) * u i - (b:ℂ) * v i‖ ^ 2) = a^2 * (1-c^2) + (b-a*c)^2 := by
  have cross (i : I) :
      ‖(a:ℂ) * u i - (b:ℂ) * v i‖ ^ 2 =
        a^2 * ‖u i‖^2 + b^2 * ‖v i‖^2 -
        2*a*b * ((starRingEnd ℂ) (u i) * v i).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  intro c
  unfold c
  simp_rw [cross]
  unfold Normalized at hu hv
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hu, hv, ← Complex.re_sum, ← inner_apply]
  ring

variable [DecidableEq I]

/-- For two normalized vectors, any error estimate on their scaled versions
bounds the trace distance. Only the reference scale must be positive. -/
theorem pure_trace_distance_of_scaled (u v : QState I) (hu : Normalized u) (hv : Normalized v)
    {a b δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (he : (∑ i, ‖(a:ℂ) * u i - (b:ℂ) * v i‖ ^ 2) ≤ δ^2) :
    (outerProduct u - outerProduct v).traceNorm / 2 ≤ δ / a := by
  refine (pure_trace_distance_le_re_inner u v hu hv).trans (Real.sqrt_le_iff.mpr
    ⟨div_nonneg hδ ha.le, ?_⟩)
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
  rw [scaled_pure_residual u v hu hv] at he
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) he

omit [DecidableEq I] in
/-- Change of Euclidean length under approximation by a scaled output. -/
theorem pure_branch_length_gap (x y : QState I) {C : ℝ} (hC : 0 ≤ C) :
    |Real.sqrt (MeasureProb x Finset.univ) - C * Real.sqrt (MeasureProb y Finset.univ)| ≤
      Real.sqrt (∑ i, ‖x i - (C:ℂ) * y i‖^2) := by
  let u : EuclideanSpace ℂ I := WithLp.toLp 2 x
  let v : EuclideanSpace ℂ I := WithLp.toLp 2 y
  have h := abs_norm_sub_norm_le u ((C:ℂ) • v)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  exact h

private theorem restore_full {x : QState I} (hx : 0 < MeasureProb x Finset.univ) (i : I) :
    (Real.sqrt (MeasureProb x Finset.univ) : ℂ) * PostMeasure x Finset.univ i = x i := by
  have hn : (Real.sqrt (MeasureProb x Finset.univ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  simp only [PostMeasure, collapse_apply, Finset.mem_univ, ite_true, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul]

/-- Transfer a scaled vector error to the actual branch. The strict gap
ensures both conditional states exist. The probability lower bound prices
the scale `C`, while the trace distance uses the vector error divided
by the length of the reference `x`. -/
theorem conditional_trace_of_scaled_error (x y : QState I) {C ε : ℝ} (hC : 0 < C)
    (hgap : ε < Real.sqrt (MeasureProb x Finset.univ))
    (he : Real.sqrt (∑ i, ‖x i - (C:ℂ) * y i‖^2) ≤ ε) :
    0 < MeasureProb y Finset.univ ∧
    ((Real.sqrt (MeasureProb x Finset.univ) - ε)/C)^2 ≤ MeasureProb y Finset.univ ∧
    ∃ u v, ConditionalState x = some u ∧ ConditionalState y = some v ∧
      (outerProduct u - outerProduct v).traceNorm / 2 ≤
        ε / Real.sqrt (MeasureProb x Finset.univ) := by
  have hε := (Real.sqrt_nonneg _).trans he
  have hx := hε.trans_lt hgap
  have h₁ := le_trans (le_abs_self _) ((pure_branch_length_gap x y hC.le).trans he)
  have hy : 0 < Real.sqrt (MeasureProb y Finset.univ) :=
    pos_of_mul_pos_right (show 0 < C * Real.sqrt (MeasureProb y Finset.univ)
      by linarith only [h₁,hgap]) hC.le
  have px := Real.sqrt_pos.mp hx
  have py := Real.sqrt_pos.mp hy
  refine ⟨py,?_,PostMeasure x Finset.univ,PostMeasure y Finset.univ,?_,?_,?_⟩
  · have hl : (Real.sqrt (MeasureProb x Finset.univ) - ε)/C ≤
        Real.sqrt (MeasureProb y Finset.univ) := by
      rw [div_le_iff₀ hC, mul_comm]
      linarith only [h₁]
    exact (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hgap.le) hC.le) hl 2).trans_eq
      (Real.sq_sqrt py.le)
  · simp [ConditionalState, px]
  · simp [ConditionalState, py]
  apply pure_trace_distance_of_scaled _ _ (normalized_postMeasure px)
    (normalized_postMeasure py) (b := C * Real.sqrt (MeasureProb y Finset.univ)) hx hε
  simp only [Complex.ofReal_mul, mul_assoc, restore_full px, restore_full py]
  exact (Real.sqrt_le_iff.mp he).2

end Qatlib.Concepts.MixedFidelity.FidelityMetric
