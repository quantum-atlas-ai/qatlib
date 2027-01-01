/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.SearchBudget
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.AmplitudeCountingConsumers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An attainable counterexample to the step-7 bound in Equation (9)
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

def chosen : Finset (Fin 8) := {0,1,2,3,4}

theorem prepared :
    MeasureProb (preparedAAState (QFTMatrix 8) 0) chosen = 5/8 := by
  rw [show (0:Fin 8) = ⟨0,by decide⟩ by rfl,prepared_qft_mark_mass]
  norm_num [show chosen.card = 5 by decide]

theorem pair_step (a t : ℝ) :
    sin (a+t) = 2*cos t*sin a - sin (a-t) := by
  rw [Real.sin_add,Real.sin_sub]
  ring

theorem amplitudes (h : sin θ ^ 2 = 5/8) :
    sin (3*θ) = sin θ / 2 ∧ sin (5*θ) = -5 * sin θ / 4 ∧ sin (7*θ) = sin θ / 8 := by
  have hc : cos (2*θ) = -1/4 := by rw [Real.cos_two_mul_eq_one_sub,h]; norm_num
  have ha := pair_step θ (2*θ)
  rw [show θ + 2 * θ = 3*θ by ring, show θ - 2*θ = -θ by ring,Real.sin_neg,hc] at ha
  have hb := pair_step (3*θ) (2*θ)
  rw [show 3*θ + 2*θ = 5*θ by ring,show 3*θ - 2*θ = θ by ring,hc] at hb
  have hd := pair_step (5*θ) (2*θ)
  rw [show 5*θ + 2*θ = 7*θ by ring,show 5*θ - 2*θ = 3*θ by ring,hc] at hd
  exact ⟨by linarith only [ha],by linarith only [ha,hb],by linarith only [ha,hb,hd]⟩

def outcome (d : ℕ) := depthSuccessMass (QFTMatrix 8) 0 chosen d

theorem three_depths :
    outcome 1 = 5/32 ∧ outcome 2 = 125/128 ∧ outcome 3 = 5/512 := by
  let a := sqrt (5/8)
  let x := Real.arcsin a
  have h₀ : 0 < a := by unfold a; positivity
  have h₁ : a < 1 := by
    unfold a
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/8)]
  have hp : 0 < x := Real.arcsin_pos.mpr h₀
  have hu : x < pi/2 := Real.arcsin_lt_pi_div_two.mpr h₁
  have hh : sin x ^ 2 = 5/8 := by
    rw [show sin x = a from Real.sin_arcsin (by linarith only [h₀]) h₁.le]
    exact Real.sq_sqrt (by norm_num)
  obtain ⟨h3,h5,h7⟩ := amplitudes hh
  have he (d : ℕ) : outcome d = sin ((2*(d:ℝ)+1)*x)^2 :=
    depthSuccessMass_eq_sin _ _ _ x d (qftMatrix_unitary (by decide)) hp hu
      (prepared.trans hh.symm)
  rw [he,he,he]
  norm_num [h3,h5,h7,div_pow,mul_pow,hh]

theorem pilot_window :
    sourceWindowAverage (QFTMatrix 8) 0 chosen 2 = 145/256 := by
  simp only [sourceWindowAverage,Fin.sum_univ_two]
  change (outcome 1 + outcome 2) / ((2:ℕ):ℝ) = _
  rw [three_depths.1,three_depths.2.1]
  norm_num

theorem step_seven :
    sourceWindowAverage (QFTMatrix 8) 0 chosen 3 = 195/512 := by
  rw [sourceWindowAverage,Fin.sum_univ_succ,Fin.sum_univ_two]
  change (outcome 1 + (outcome 2 + outcome 3)) / ((3:ℕ):ℝ) = _
  rw [three_depths.1,three_depths.2.1,three_depths.2.2]
  norm_num

theorem violates :
    sourceWindowAverage (QFTMatrix 8) 0 chosen (qSearchWindow 4) <
      1/2 * (1 - 1/(2*(qSearchWindow 4:ℝ)*sqrt (5/8))) := by
  rw [show qSearchWindow 4 = 3 by decide,step_seven]
  have hs : 3/4 < sqrt (5/8) :=
    (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 3/4)).mpr (by norm_num)
  have hb : 1/(2*(↑(3:ℕ):ℝ)*sqrt (5/8)) < 2/9 := by
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    linarith only [hs]
  linarith only [hb]

end Qatlib.Papers.AmpEstBrass00.MainResults.Window
