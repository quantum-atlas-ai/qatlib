module

import Qatlib.Papers.ManyBodyLearn21.GroundLearning.FourierFaces
import Qatlib.Papers.ManyBodyLearn21.GroundLearning.OrbitReadout
import Qatlib.Papers.ManyBodyLearn21.GroundLearning.ShadowStorage
import Qatlib.Papers.ManyBodyLearn21.GroundLearning.Simultaneous
import Qatlib.Papers.SepGyurik23.LearningModels.CubeCorners
import Qatlib.Papers.SepGyurik23.LearningModels.GateReadout
import Qatlib.Papers.SepGyurik23.LearningModels.HistoryWeights
import Mathlib.Tactic.NormNum

/-!
# Learning records and fixed-source diagnostics

The consumers check the printed Fourier cutoff, the finite shadow record,
the finite transition error, the history-weight correction and the exact
three-query interpolation identity through ordinary imports.
-/

set_option autoImplicit false

namespace QatlibTests.LearnedReadouts

open Qatlib.Papers.ManyBodyLearn21 Qatlib.Papers.SepGyurik23
open Qatlib.Foundations.PureStateMath Qatlib.Concepts.ShadowModels.ShadowChannel
open MeasureTheory
open scoped Classical

/-- Three stored bits preserve both the measured axis and the observed sign. -/
theorem recover_site (r : Fin 3 × Bool) : readSite (writeSite r) = r :=
  read_write r

/-- The mean squared error exceeds the stated one-dimensional cutoff bound. -/
theorem ramp_exceeds_cutoff :
    1 / (Real.pi ^ 2 * (3 / 4 : ℝ) ^ 2) < (∫ x : ℝ in (-1)..1, (x - 0)^2) / 2 := by
  rw [cube_truncation_fails.1]
  exact cube_truncation_fails.2.2

/-- The printed history branch coefficients lose norm for a nontrivial error. -/
theorem history_normalization_witness : (1 - (1 / 2 : ℝ))^2 + (1 / 2 : ℝ)^2 < 1 :=
  (printed_branch_norm (1 / 2) (by norm_num) (by norm_num)).1

/-- An observable response is recovered from measurements at three fixed phases. -/
theorem recover_gate_readout {I : Type} [Fintype I] [DecidableEq I]
    (P O ρ : Matrix I I ℂ) (hsq : P * P = 1) (hh : P.conjTranspose = P) (θ : ℝ) :
    readThree (gateReadout P O ρ 0) (gateReadout P O ρ (Real.pi / 2))
      (gateReadout P O ρ Real.pi) θ = gateReadout P O ρ θ :=
  three_gate_queries P O ρ hsq hh θ

end QatlibTests.LearnedReadouts
