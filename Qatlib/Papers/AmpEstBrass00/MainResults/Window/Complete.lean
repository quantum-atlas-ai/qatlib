/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Window.Corrected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bound in Equation (9) applies to the whole round
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Window

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open BHMTQSearch
open scoped ENNReal

open Real (sin cos)

variable {θ : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} {M : ℕ}

theorem below_half (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I)
    (hp : 0 < θ) (hu : θ < pi/2) (ha : MeasureProb (preparedAAState A j) S = sin θ ^ 2)
    (hb : sin θ ^ 2 ≤ 1/2) (hM : 0 < M) :
    target (sin θ ^ 2) M ≤ sourceWindowAverage A j S M := by
  have hn := div_nonneg (sub_nonneg.mpr hb) (by positivity : 0 ≤ (M:ℝ))
  exact (le_add_of_nonneg_right hn).trans
    (corrected_seven hA j S hp hu ha (by linarith only [hb]) hM)

theorem dominates (a w : ℝ) (m : ℕ) (hp : 0 ≤ a) (hu : a ≤ 1)
    (hw : 0 ≤ w) (hl : a ≤ 1/2 → target a m ≤ w) :
    target a m ≤ a + (1-a)*w := by
  have ht := target_half a m
  rcases le_total a (1/2) with h|h
  · have hb := mul_le_mul_of_nonneg_left (hl h) (sub_nonneg.mpr hu)
    have hx := mul_le_mul_of_nonneg_left ht hp
    linarith only [hb,hx,hp]
  · exact (ht.trans h).trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) hw))

/-- The direct sample and the actual fallback depths 1 through M
satisfy the printed bound together for every positive window size. -/
theorem complete (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I)
    (hp : 0 < θ) (hu : θ < pi/2) (ha : MeasureProb (preparedAAState A j) S = sin θ ^ 2)
    (hM : 0 < M) :
    target (sin θ ^ 2) M ≤ sin θ ^ 2 + (1-sin θ ^ 2) * sourceWindowAverage A j S M := by
  apply dominates _ _ _ (sq_nonneg _) (Real.sin_sq_le_one _)
  · exact div_nonneg (sum_nonneg fun _ _ => depthSuccessMass_nonneg _ _ _ _) (by positivity)
  · exact fun h => below_half hA j S hp hu ha h hM

theorem complete_round (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I)
    (hp : 0 < θ) (hu : θ < pi/2) (ha : MeasureProb (preparedAAState A j) S = sin θ ^ 2)
    (l : ℕ) :
    target (sin θ ^ 2) (qSearchWindow l) ≤
      roundSuccessMass (sourceQSearchRound A hA j S l) := by
  rw [sourceRound_successMass,ha]
  exact complete hA j S hp hu ha (qSearchWindow_pos _)

theorem direct_dominates (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I)
    (ha : 3/4 ≤ MeasureProb (preparedAAState A j) S) (n : ℕ) :
    sourceSurvival A hA j S n ≤ ENNReal.ofReal (1/4)^n := by
  apply le_trans (sourceSurvival_le_pow A hA j S n)
  apply pow_le_pow_left'
  exact ENNReal.ofReal_le_ofReal (by linarith only [ha])

end Qatlib.Papers.AmpEstBrass00.MainResults.Window
