/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Window.Counterexample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restoring the boundary term in the success bound for depths 1 through M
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

def target (a : ℝ) (m : ℕ) := 1/2 * (1 - 1/(2*(m:ℝ)*sqrt a))

theorem target_half (a : ℝ) (m : ℕ) : target a m ≤ 1/2 := by
  unfold target
  exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ (by positivity))

theorem factor_bound (hp : 0 < θ) (hu : θ < pi/2) (ha : sin θ ^ 2 ≤ 3/4) :
    sqrt (sin θ ^ 2) ≤ sin (2*θ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith only [hp,hu])
  have hc := Real.cos_pos_of_mem_Ioo (x:=θ) ⟨by linarith only [hp,hu],hu⟩
  have hh : 1/2 ≤ cos θ := by nlinarith only [Real.sin_sq_add_cos_sq θ,ha,hc]
  rw [Real.sqrt_sq hs.le,Real.sin_two_mul]
  linarith only [mul_le_mul_of_nonneg_left hh hs.le]

theorem sum_lower (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I)
    (hp : 0 < θ) (hu : θ < pi/2) (ha : MeasureProb (preparedAAState A j) S = sin θ ^ 2)
    (hb : sin θ ^ 2 ≤ 3/4) (hM : 0 < M) :
    ((M:ℝ)+1)/2 - 1/(4*sqrt (sin θ ^ 2)) - sin θ ^ 2 ≤
      ∑ i : Fin M, depthSuccessMass A j S (sourceDepth M i) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith only [hp,hu])
  have hh := Real.sin_pos_of_pos_of_lt_pi (x:=2*θ) (by positivity) (by linarith only [hu])
  rw [sourceWindowSum_closed A j S θ M hA hM hp hu ha]
  have hi := factor_bound hp hu hb
  have h₁ := div_le_div_of_nonneg_right (Real.sin_le_one (4 * ((M:ℝ)+1) * θ))
    (by positivity : 0 ≤ 4*sin (2*θ))
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (by positivity : 0 < 4 * sqrt (sin θ ^ 2))
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4))
  have he : ((M:ℝ)+1) * (sin (4*((M:ℝ)+1)*θ) / (4*((M:ℝ)+1)*sin (2*θ))) =
      sin (4*((M:ℝ)+1)*θ) / (4*sin (2*θ)) := by field_simp
  push_cast
  rw [mul_sub,he]
  linarith only [h₁,h₂]

/-- The extra term accounts for the excluded depth 0. For a ≤ 1/2 it
is nonnegative. For larger densities it cannot simply be dropped. -/
theorem corrected_seven (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I)
    (hp : 0 < θ) (hu : θ < pi/2) (ha : MeasureProb (preparedAAState A j) S = sin θ ^ 2)
    (hb : sin θ ^ 2 ≤ 3/4) (hM : 0 < M) :
    target (sin θ ^ 2) M + (1/2 - sin θ ^ 2) / M ≤ sourceWindowAverage A j S M := by
  rw [sourceWindowAverage,le_div_iff₀ (by positivity)]
  apply le_trans _ (sum_lower hA j S hp hu ha hb hM)
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith only [hp,hu])
  unfold target
  rw [Real.sqrt_sq hs.le]
  exact le_of_eq (by field_simp; ring)

end Qatlib.Papers.AmpEstBrass00.MainResults.Window
