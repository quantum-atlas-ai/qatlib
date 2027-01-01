/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Demand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Grid rounding and accuracy for both branches of Approx_Count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {N M k : ℕ}

variable {t : ℕ} {ε : ℝ}

theorem grid_range {v : ℝ} (hv : 0 ≤ v) (b : Bool) :
    10 * pi * v ≤ (grid b v:ℝ) ∧ (grid b v:ℝ) < 10 * pi * v + 2 := by
  cases b
  · simp only [grid, Bool.false_eq_true, ite_false]
    refine ⟨Nat.le_ceil _, ?_⟩
    linarith only [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 10 * pi * v)]
  · simp only [grid, ite_true, Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · linarith only [Nat.le_ceil (5 * pi * v)]
    · linarith only [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 5 * pi * v)]

theorem parity_cost {v : ℝ} (hv : 0 ≤ v) :
    grid false v ≤ grid true v ∧ grid true v ≤ grid false v + 1 := by
  have h₀ := (grid_range hv false).1
  have h₁ := grid_range hv true
  have hlo : (⌈10 * pi * v⌉₊ : ℕ) ≤ grid true v := Nat.ceil_le.mpr h₁.1
  have hhi : (grid true v:ℝ) < grid false v + (2:ℝ) := by linarith only [h₀,h₁.2]
  have h : grid true v < grid false v + 2 := by exact_mod_cast hhi
  exact ⟨hlo, by omega⟩

theorem grid_even (r : Record N ε) : 2 ∣ resolution true r :=
  ⟨⌈5 * pi * selected r⌉₊,rfl⟩

theorem resolution_two (hε : 0 < ε) (hu : ε ≤ 1) (b : Bool) (r : Record N ε) :
    2 ≤ resolution b r := by
  have hp := selected_one hε hu r
  have hh := (grid_range (zero_le_one.trans hp) b).1
  have h : (2:ℝ) ≤ grid b (selected r) := by
    linarith only [hh,Real.pi_gt_three,mul_le_mul_of_nonneg_left hp Real.pi_pos.le]
  exact_mod_cast h

theorem resolution_cost (hε : 0 < ε) (hu : ε ≤ 1) (b : Bool) (r : Record N ε) :
    (resolution b r:ℝ) ≤ 42 * selected r := by
  have hp := selected_one hε hu r
  have hz := zero_le_one.trans hp
  unfold resolution
  linarith only [hp,(grid_range hz b).2,mul_le_mul_of_nonneg_right Real.pi_lt_four.le hz]

theorem accurate {d : ℝ} (hd : 0 < d) (hM : 2 ≤ M)
    (hg : 10 * pi * need N t d ≤ (M:ℝ)) :
    nextCor4Window M 1 N t < d/3 := by
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hA := le_trans (mul_le_mul_of_nonneg_left
    (show sqrt ((N:ℝ)/d) ≤ need N t d from le_max_left _ _) (by positivity : 0 ≤ 10*pi)) hg
  have hB := le_trans (mul_le_mul_of_nonneg_left
    (show sqrt ((t:ℝ)*(N-t:ℝ))/d ≤ need N t d from le_max_right _ _)
    (by positivity : 0 ≤ 10*pi)) hg
  have first : 2 * pi * sqrt ((t:ℝ)*(N-t:ℝ)) / M ≤ d/5 := by
    rw [← mul_div_assoc, div_le_iff₀ hd] at hB
    rw [div_le_iff₀ hm]
    linarith only [hB]
  have second : pi^2 * N / (M:ℝ)^2 ≤ d/100 := by
    have h := pow_le_pow_left₀ (by positivity) hA 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hd] at h
    rw [div_le_iff₀ (by positivity)]
    linarith only [h]
  simp only [nextCor4Window, Nat.cast_one, one_pow, mul_one]
  linarith only [first,second,hd]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
