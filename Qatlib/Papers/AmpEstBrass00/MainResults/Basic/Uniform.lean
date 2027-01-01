/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Certainty
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What the empty-input cost in Theorem 15 actually implies
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Basic

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N M k : ℕ}

variable {ε : ℝ}

/-- Source slots for steps 1–6, including the last grid even if all
previous counts were zero. -/
def originalCost (hN : 0 < N) (S : Finset (Fin N)) (ε : ℝ) :=
  (doubling hN S).expect (fun ω => (basicApproxCountTotalCost N ε ω:ℝ))

theorem empty_ledger (hN : 0 < N) (ε : ℝ) :
    originalCost hN ∅ ε =
      2 * (2:ℝ)^basicApproxCountLoopCap N - 2 +
      (⌈20*pi^2/ε*(2:ℝ)^basicApproxCountLoopCap N⌉₊:ℝ) :=
  bhmt_basic_approx_count_zero_cost hN ∅ rfl ε

theorem empty_bounds (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1) :
    40*pi^2/ε * sqrt N ≤ originalCost hN ∅ ε ∧
    originalCost hN ∅ ε ≤ (9+80*pi^2/ε) * sqrt N :=
  (bhmt_basic_approx_count_expected_cost N ∅ hN ε e u).1 rfl

/-- At fixed tolerance the printed order is valid. -/
theorem fixed_tolerance (e : 0 < ε) (u : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 0 < N),
      sqrt N ≤ originalCost hN ∅ ε ∧ originalCost hN ∅ ε ≤ C * sqrt N := by
  refine ⟨9+80*pi^2/ε,by positivity, fun N hN => ?_⟩
  obtain ⟨hl,hu⟩ := empty_bounds hN e u
  refine ⟨le_trans ?_ hl,hu⟩
  apply le_mul_of_one_le_left (by positivity)
  rw [le_div_iff₀ e]
  nlinarith only [u,Real.pi_gt_three]

/-- The two-parameter upper bound fails even if only large N are tested:
at ε = 1/N the ratio to the stated empty-input scale grows linearly. -/
theorem no_uniform_empty (C : ℝ) (L : ℕ) :
    ∃ (N : ℕ) (hN : 0 < N), L ≤ N ∧ 0 < 1/(N:ℝ) ∧ 1/(N:ℝ) ≤ 1 ∧
      C * sqrt N < originalCost hN ∅ (1 / N) := by
  let n := L + ⌈C⌉₊ + 1
  have hn : 0 < n := by unfold n; omega
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 < 1/(n:ℝ) := by positivity
  have hu : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using h)
  refine ⟨n,hn,by unfold n; omega,he,hu,?_⟩
  apply lt_of_lt_of_le _ (empty_bounds hn he hu).1
  apply mul_lt_mul_of_pos_right _ (by positivity)
  rw [div_div_eq_mul_div,div_one]
  have hc : C < n := lt_of_le_of_lt (Nat.le_ceil C)
    (by exact_mod_cast (show ⌈C⌉₊ < n by unfold n; omega))
  exact hc.trans_le (le_mul_of_one_le_left (by positivity)
    (by nlinarith only [Real.pi_gt_three]))

end Qatlib.Papers.AmpEstBrass00.MainResults.Basic
