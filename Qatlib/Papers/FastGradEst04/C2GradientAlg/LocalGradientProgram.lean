/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Variational.GradientOracle.C2GradientAlg.NumericalGradientAlgorithmStat
public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Local smoothness for the single-query gradient program

[Jordan2005Gradient] expands the sampled function around the point of interest.
The finite-grid probability bound only needs a convex open neighborhood containing
that point and the sampled grid. The rounded value-oracle word, its target-register
preparation, and its error constants are the same as in the global smoothness model.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.SignalPrimitive.GridGradient
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.GradientOracle.ReadoutWindow
open Qatlib.Concepts.GradientOracle.ValueKickback
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open scoped Classical BigOperators

noncomputable section

namespace Qatlib.Papers.FastGradEst04.C2GradientAlg

/-- Taylor's first-order remainder with a Hessian bound on a convex open set
containing the two endpoints. -/
theorem local_second_derivative_remainder {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (x v : EuclideanSpace ℝ (Fin d)) (H : ℝ) (hU : IsOpen U) (hc : Convex ℝ U)
    (hf : ContDiffOn ℝ 2 f U) (hessian : ∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ H)
    (hx : x ∈ U) (hy : x + v ∈ U) :
    |f (x + v) - f x - (fderiv ℝ f x) v| ≤ H * ‖v‖ ^ 2 / 2 := by
  have hcf (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ U) : ContDiffAt ℝ 2 f y :=
    (hf y hy).contDiffAt (hU.mem_nhds hy)
  have hdf (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ U) : DifferentiableAt ℝ f y :=
    (hcf y hy).differentiableAt (by norm_num)
  have hddf (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ U) :
      DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hcf y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hline_mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • v ∈ U := by
    have hn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hsum : 1 - t + t = 1 := by ring
    have hm := hc hx hy hn ht.1 hsum
    rw [smul_add, ← add_assoc, ← add_smul, hsum, one_smul] at hm
    exact hm
  let r : ℝ → ℝ := fun t => f (x + t • v) - f x - t * (fderiv ℝ f x) v
  let r' : ℝ → ℝ := fun t => (fderiv ℝ f (x + t • v)) v - (fderiv ℝ f x) v
  have hr (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt r (r' t) t := by
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa only [Pi.add_apply, zero_add, one_smul] using!
        (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
    simpa [r, r', smul_eq_mul] using!
      (((hdf _ (hline_mem t ht)).hasFDerivAt.comp_hasDerivAt t hl).sub_const (f x)).sub
        ((hasDerivAt_id t).mul_const ((fderiv ℝ f x) v))
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖r' t‖ ≤ H * ‖v‖ ^ 2 * t := by
    have hLip := hc.norm_image_sub_le_of_norm_fderiv_le hddf hessian hx
      (hline_mem t ⟨ht.1, ht.2.le⟩)
    calc
      ‖r' t‖ = ‖(fderiv ℝ f (x + t • v) - fderiv ℝ f x) v‖ := rfl
      _ ≤ ‖fderiv ℝ f (x + t • v) - fderiv ℝ f x‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (H * ‖x + t • v - x‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hLip (norm_nonneg _)
      _ = H * ‖v‖ ^ 2 * t := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        ring
  have hquad (t : ℝ) : HasDerivAt (fun t : ℝ => H * ‖v‖ ^ 2 * t ^ 2 / 2)
      (H * ‖v‖ ^ 2 * t) t := by
    convert! (((hasDerivAt_id t).pow 2).const_mul (H * ‖v‖ ^ 2)).div_const 2 using 1
    simp only [id_eq]
    ring
  have hresult := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hr t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hr t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (B := fun t : ℝ => H * ‖v‖ ^ 2 * t ^ 2 / 2)
    (by simp [r]) hquad hbound (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  simpa [r, Real.norm_eq_abs] using! hresult

/-- Sampling a function smooth on a neighborhood of its grid gives the same
one-query finite-precision gradient guarantee. The probability is evaluated
on the actual run, including the Fourier preparation of its target register. -/
theorem local_numerical_gradient (d M Q : ℕ) (hM : 0 < M) [NeZero Q]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (H h w : ℝ)
    (hU : IsOpen U) (hc : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U)
    (hessian : ∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ H)
    (hx : x ∈ U) (hgrid : ∀ z, x + gradientGridOffset d M h z ∈ U)
    (hM2 : 2 ≤ M) (hh : 0 < h) (hw0 : 0 < w) (hw : w ≤ 1 / 8)
    (hg : ∀ j : Fin d, |(fderiv ℝ f x) (EuclideanSpace.single j 1)| ≤ 1 / 4) :
    let g := fun j : Fin d => (fderiv ℝ f x) (EuclideanSpace.single j 1)
    let φ := fun z => (M : ℝ) / h * f (x + gradientGridOffset d M h z)
    let v := gradientValueRoundedTable d M Q φ
    let S := Finset.univ.filter (fun z => ∀ j : Fin d, |signedGridValue M (z j) - g j| ≤ w)
    let W := gradientValueProgram d M Q
    MeasureProb (Run (gradientValueOracle Q v) W
      (TensorState (Ket (gradientZero d M hM)) (Ket 1))) (S ×ˢ Finset.univ) ≥
      1 - 16 * d / ((M : ℝ) * w) - Real.pi * M * H * h * d / 2 - 2 * Real.pi / (Q : ℝ) ∧
    QueryCount W = 1 ∧ GateCount W = 2 * d + 1 := by
  dsimp only
  let g := fun j : Fin d => (fderiv ℝ f x) (EuclideanSpace.single j 1)
  let φ := fun z => (M : ℝ) / h * f (x + gradientGridOffset d M h z)
  let c := (M : ℝ) / h * f x - (M : ℝ) / 2 * ∑ j : Fin d, g j
  let v := gradientValueRoundedTable d M Q φ
  let S := Finset.univ.filter
    (fun z : GradientGrid d M => ∀ j : Fin d, |signedGridValue M (z j) - g j| ≤ w)
  have hH : 0 ≤ H := (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (hessian x hx)
  have hphase (z : GradientGrid d M) :
      |φ z - (c + ∑ j : Fin d, g j * (z j).val)| ≤ (M : ℝ) * H * h * d / 8 := by
    have hlinear : (fderiv ℝ f x) (gradientGridOffset d M h z) =
        ∑ j : Fin d, h * ((z j).val / (M : ℝ) - 1 / 2) * g j :=
      gradient_linear_coordinates d _ _
    have he : φ z - (c + ∑ j : Fin d, g j * (z j).val) =
        (M : ℝ) / h * (f (x + gradientGridOffset d M h z) - f x -
          (fderiv ℝ f x) (gradientGridOffset d M h z)) := by
      dsimp only [φ, c]
      rw [hlinear, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      have hsum : ∑ j : Fin d, (M : ℝ) / h * (h * ((z j).val / (M : ℝ) - 1 / 2) * g j) =
          ∑ j : Fin d, (g j * (z j).val - (M : ℝ) / 2 * g j) := by
        apply Finset.sum_congr rfl
        intro j _
        have hMr : (M : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hsum, Finset.sum_sub_distrib]
      abel
    rw [he, abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (M : ℝ) / h * (H * ‖gradientGridOffset d M h z‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left
          (local_second_derivative_remainder f U x _ H hU hc hf hessian hx (hgrid z))
          (by positivity)
      _ ≤ (M : ℝ) / h * (H * ((d : ℝ) * h ^ 2 / 4) / 2) := by
        gcongr
        exact gradient_grid_offset_norm_sq d M hM h z
      _ = _ := by field_simp; ring
  let T := Finset.univ.filter
    (fun z : GradientGrid d M => ∀ j : Fin d, phaseDistance ((z j).val / (M : ℝ)) (g j) ≤ w)
  have hT : T ⊆ S := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    exact gradient_signed_decode_window M hM (z j) (g j) w (hg j) hw
      ((Finset.mem_filter.mp hz).2 j)
  have hideal := gradient_actual_phase_error_transport d M hM g c w _ φ
    hM2 hw0 (by positivity) hphase
  have hmono := measureProb_mono (gradientReadout d M hM φ) hT
  have hround := gradient_value_precision_actual_readout_event d M Q hM v φ
    (1 / (2 * (Q : ℝ))) S (by positivity) (gradient_value_rounded_table_precision d M Q φ)
  have hround' := (abs_le.mp hround).1
  have hround_scale : 4 * Real.pi * (1 / (2 * (Q : ℝ))) = 2 * Real.pi / (Q : ℝ) := by ring
  rw [hround_scale] at hround'
  have hprep := gradient_char_prep_inverse_qft d M hM Q
  have hrun : Run (gradientValueOracle Q v) (gradientCharPrep d M Q)
      (TensorState (Ket (gradientZero d M hM)) (Ket 1)) =
      TensorState (Ket (gradientZero d M hM)) (gradientKickState Q) := by
    simpa only [gradientCharPrep, run_gate, run_nil] using! hprep.1
  have hword := gradient_value_one_query_clean_fourier_consumer d M Q hM v
  have hprob : MeasureProb (Run (gradientValueOracle Q v) (gradientValueProgram d M Q)
      (TensorState (Ket (gradientZero d M hM)) (Ket 1))) (S ×ˢ Finset.univ) =
      MeasureProb (gradientReadout d M hM (gradientValuePhase Q v)) S := by
    rw [gradientValueProgram, run_append, hrun]
    exact gradient_value_actual_data_marginal d M Q hM v S
  constructor
  · change MeasureProb (Run (gradientValueOracle Q v) (gradientValueProgram d M Q)
      (TensorState (Ket (gradientZero d M hM)) (Ket 1))) (S ×ˢ Finset.univ) ≥ _
    rw [hprob]
    change MeasureProb (gradientReadout d M hM φ) T ≥ _ at hideal
    linarith only [hideal, hmono, hround']
  · unfold gradientValueProgram
    rw [queryCount_append, gateCount_append, hprep.2.1, hprep.2.2, hword.2.1, hword.2.2]
    constructor <;> omega

end Qatlib.Papers.FastGradEst04.C2GradientAlg
