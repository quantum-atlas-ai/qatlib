/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.HilbertFrames.ContinuousFrame

set_option warningAsError true

open MeasureTheory Qatlib.Foundations.HilbertFrames
open scoped InnerProductSpace

example {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] (i : I) (a : ℝ) :
    ∫ _j : I, frameTerm (1 : ℝ) (a • (1 : ℝ)) ∂Measure.dirac i = a • (1 : ℝ) :=
  unit_frame_dirac_reconstruct i 1 (by simp) a

noncomputable example {I : Type*} [MeasurableSpace I] (μ : Measure I) (v : I → ℝ)
    (hv : AEStronglyMeasurable v μ) (he : Integrable (fun i => ‖v i‖ ^ 2) μ) :
    ℝ →L[ℝ] ℝ :=
  finiteEnergyFrameOperator μ v hv he

example (a : ℝ) :
    ∫ _j : Unit, ⟪(1 : ℝ), a • (1 : ℝ)⟫_ℝ ^ 2 ∂Measure.dirac () = ‖a • (1 : ℝ)‖ ^ 2 :=
  unit_frame_dirac_parseval () 1 (by simp) a

example (a : ℝ) :
    finiteEnergyFrameOperator (Measure.dirac ()) (fun _ : Unit => (1 : ℝ))
      aestronglyMeasurable_const (integrable_const _) a = a := by
  change ∫ _j : Unit, frameTerm (1 : ℝ) a ∂Measure.dirac () = a
  simpa only [smul_eq_mul, mul_one] using unit_frame_dirac_reconstruct () (1 : ℝ) (by simp) a
