/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Known.Retry

import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Sharp order for known-amplitude restarts and the domain of the displayed upper bound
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

/-- Multiplying the applications in one trial by the initial success amplitude puts
the result between absolute constants, including the no-iteration regime. -/
theorem per_trial (hl : 0 < θ) (hu : θ ≤ pi / 2) :
    let n := 2 * (groverIterations θ : ℝ) + 1
    1 / 2 ≤ n * Real.sin θ ∧ n * Real.sin θ ≤ 3 := by
  intro n
  have hs := Real.sin_pos_of_pos_of_lt_pi hl (by linarith [Real.pi_pos])
  have hp := Real.mul_le_sin hl.le hu
  have hl' : pi / (4 * θ) < (groverIterations θ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hh : 2 * θ ≤ pi * Real.sin θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hp
    linarith
  have ht := (div_lt_iff₀ (by positivity : 0 < 4 * θ)).mp hl'
  have h₁ := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (groverIterations θ : ℝ) + 1 by positivity)
  have h₂ := (le_div_iff₀ (by positivity : 0 < 4 * Real.sin θ)).mp
    (groverIterations_le hl hs)
  unfold n
  constructor
  · apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
    linarith only [ht, h₁, show 0 ≤ pi * (groverIterations θ : ℝ) * Real.sin θ by positivity]
  linarith [Real.pi_lt_d2, Real.sin_le_one θ]

/-- The exact expectation from the retry law has the source order uniformly over all
positive initial success probabilities. -/
theorem retry_order (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (hl : 0 < θ) (hu : θ ≤ pi / 2)
    (ha : MeasureProb (preparedAAState A j) S = Real.sin θ ^ 2) :
    let a := MeasureProb (preparedAAState A j) S
    let n := (preparedInputQueries (preparedAAWord j (groverIterations θ)) : ℝ)
    let e := n / success A j S θ
    1 / (2 * sqrt a) ≤ e ∧ e ≤ 6 / sqrt a ∧
      (a < 1 → e ≤ n / (1 - a)) ∧ (a ≤ 1/2 → n / (1 - a) ≤ 6 / sqrt a) := by
  intro a n e
  have hs := Real.sin_pos_of_pos_of_lt_pi hl (by linarith [Real.pi_pos])
  have he : sqrt a = Real.sin θ := by unfold a; rw [ha, Real.sqrt_sq hs.le]
  obtain ⟨hp, ht, hn, _⟩ := trial A hA j S hl hu ha
  have hmin : 1 / 2 ≤ success A j S θ := by
    linarith [(max_le_iff.mp hp).1, (max_le_iff.mp hp).2]
  have hp' : 0 < success A j S θ := by linarith
  have hn' : n = 2 * (groverIterations θ : ℝ) + 1 := by unfold n; rw [hn]; push_cast; rfl
  have h0 : 0 ≤ n := Nat.cast_nonneg _
  have h₁ : 1 / 2 ≤ n * sqrt a := by rw [hn', he]; exact (per_trial hl hu).1
  have h₂ : n * sqrt a ≤ 3 := by rw [hn', he]; exact (per_trial hl hu).2
  have hx : 0 < sqrt a := he.symm ▸ hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (div_le_div_iff₀ (by positivity) hp').mpr
    linarith
  · apply (div_le_div_iff₀ hp' hx).mpr
    linarith
  · exact fun h => div_le_div_of_nonneg_left h0 (sub_pos.mpr h) (max_le_iff.mp hp).1
  intro h
  apply (div_le_div_iff₀ (by linarith) hx).mpr
  linarith

/-- The displayed ratio on p. 5 is unbounded as the initial probability approaches
one, even though actual search then needs no iterates. -/
theorem printed_ratio_large (K : ℝ) (hK : 2 < K) :
    let a := 1 - 1 / K
    1 / 2 < a ∧ a < 1 ∧ 1 / (1 - a) = K := by
  intro a
  have hp : 0 < K := by linarith
  have h : 1 / K < 1 / 2 := (div_lt_div_iff₀ hp (by norm_num)).mpr (by linarith)
  unfold a
  exact ⟨by linarith, by linarith [one_div_pos.mpr hp], by field_simp; ring⟩

end Qatlib.Papers.QCounting98.MainResults.Known
