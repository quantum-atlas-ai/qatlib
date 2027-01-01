/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.SearchStopping.KnownCount.Section3KnownCountSubgoal
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedAmplitudeAmplification

@[expose] public section

/-!
# Known-amplitude search on a measured circuit at the exact printed iteration count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Known

open Real (pi sqrt)
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.BornMetrics.EventProbability

variable {I : Type} [Fintype I] [DecidableEq I] {θ : ℝ}

/-- The measured success probability of one amplified attempt. -/
def success (A : Matrix I I ℂ) (j : I) (S : Finset I) (θ : ℝ) : ℝ :=
  MeasureProb (Run (preparedMark S) (preparedAACircuit A j (groverIterations θ)) (Ket j)) S

/-- Above a quarter turn, the algorithm uses the initial preparation without any iterates. -/
theorem no_iteration (h : pi / 4 < θ) : groverIterations θ = 0 := by
  apply Nat.floor_eq_zero.mpr
  rw [div_lt_iff₀ (by linarith [Real.pi_pos] : 0 < 4*θ)]
  linarith

/-- At every positive amplitude, including one, this is the Born probability of the
entire fixed-depth circuit of Theorem 2. -/
theorem actual_success (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (hl : 0 < θ) (hu : θ ≤ pi / 2)
    (ha : MeasureProb (preparedAAState A j) S = Real.sin θ ^ 2) :
    success A j S θ = Real.sin ((2 * (groverIterations θ : ℝ) + 1) * θ) ^ 2 := by
  rcases hu.eq_or_lt with he | h
  · unfold success
    rw [no_iteration (by linarith [Real.pi_pos] : pi/4 < θ),
      (prepared_aa_actual_circuit A j S 0 hA).2.2.2, pow_zero, applyGate_one, ha]
    simp
  exact prepared_aa_born_success A j S θ (groverIterations θ) hA hl h ha

/-- The literal trial has success at least both the initial probability and its
complement. Its access list exposes both forward and inverse calls to `A`. -/
theorem trial (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (hl : 0 < θ) (hu : θ ≤ pi / 2)
    (ha : MeasureProb (preparedAAState A j) S = Real.sin θ ^ 2) :
    let a := MeasureProb (preparedAAState A j) S
    let m := groverIterations θ
    max (1-a) a ≤ success A j S θ ∧ success A j S θ ≤ 1 ∧
      preparedInputQueries (preparedAAWord j m) = 2*m+1 ∧
      preparedDataQueries (preparedAAWord j m) = m ∧
      ApplyGate (evaluatePrepared (preparedMark S) A (preparedAAWord j m)) (Ket j) =
        Run (preparedMark S) (preparedAACircuit A j m) (Ket j) := by
  intro a m
  obtain ⟨_, hd, hi, _, _, hrun⟩ := prepared_aa_separate_access_word A j S m hA
  refine ⟨?_, ?_, hi, hd, hrun⟩
  · unfold a
    rw [actual_success A hA j S hl hu ha, ha]
    have he := groverIterations_success hl hu
    refine max_le he ?_
    rcases le_or_gt θ (pi / 4) with hh | hh
    · have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(pi / 2) ≤ θ by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hh
      have ht := pow_le_pow_left₀
        (Real.sin_nonneg_of_nonneg_of_le_pi hl.le (by linarith [Real.pi_pos])) hs 2
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)] at ht
      linarith
    rw [no_iteration hh]
    simp
  rw [actual_success A hA j S hl hu ha]
  exact Real.sin_sq_le_one _

end Qatlib.Papers.QCounting98.MainResults.Known
