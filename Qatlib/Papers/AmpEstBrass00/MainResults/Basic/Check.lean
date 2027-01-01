/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Basic.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One extra count at the doubling cap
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
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection

variable {N M k : ℕ}

variable {ε : ℝ}

/-- At the cap only, use the next dyadic grid to check for zero. -/
def checkGrid (N : ℕ) := 2 * 2 ^ basicApproxCountLoopCap N

theorem valid (N : ℕ) : 2 ≤ checkGrid N := by
  unfold checkGrid
  have h : 0 < (2:ℕ)^basicApproxCountLoopCap N := by positivity
  omega

theorem check_size (hN : 0 < N) : 4 * sqrt N ≤ (checkGrid N:ℝ) := by
  unfold checkGrid
  push_cast
  linarith only [basicApproxCountLoopCap_power N hN]

/-- Chance of a zero label at the extra grid. -/
def miss (hN : 0 < N) (S : Finset (Fin N)) :=
  mass hN S (valid N) ⟨0,lt_of_lt_of_le (by decide) (valid N)⟩

theorem miss_range (hN : 0 < N) (S : Finset (Fin N)) :
    0 ≤ miss hN S ∧ miss hN S ≤ 1 := by
  refine ⟨nonnegative _ _ _ _,?_⟩
  unfold miss
  rw [← total hN S (valid N)]
  exact single_le_sum (fun z _ => nonnegative _ _ _ z) (mem_univ _)

theorem miss_empty (hN : 0 < N) : miss hN ∅ = 1 := by
  let z : Fin (checkGrid N) := ⟨0,lt_of_lt_of_le (by decide) (valid N)⟩
  rw [← total hN ∅ (valid N), sum_eq_single z]
  · rfl
  · intro i _ hi
    apply le_antisymm _ (nonnegative _ _ _ i)
    exact le_of_not_gt fun hp => hi (Fin.ext (empty_label hN (valid N) i hp))
  · simp

theorem miss_bound (hN : 0 < N) (S : Finset (Fin N)) (ht : 0 < S.card) :
    miss hN S ≤ 1 / 16 := by
  have hp := aeLaw_zero_label_mass_bound (checkGrid N) (valid N) (QFTMatrix N)
    ⟨0,hN⟩ S (qftMatrix_unitary hN) (by
      rw [prepared_qft_mark_mass]
      exact div_pos (by exact_mod_cast ht) (by exact_mod_cast hN))
  rw [prepared_qft_mark_mass] at hp
  apply le_trans hp
  have h₁ : 16 * (N:ℝ) ≤ (checkGrid N:ℝ)^2 := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),
      pow_le_pow_left₀ (by positivity) (check_size hN) 2]
  have h₂ : (1:ℝ) ≤ S.card := by exact_mod_cast ht
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact h₁.trans (le_mul_of_one_le_right (by positivity) h₂)

/-- The probability of taking the original last call. No check is
needed before the cap. At the cap a zero label returns zero immediately. -/
def pass (hN : 0 < N) (S : Finset (Fin N)) (ω : History N) : ℝ :=
  if basicApproxCountStop N ω = basicApproxCountLoopCap N then 1 - miss hN S else 1

theorem pass_range (hN : 0 < N) (S : Finset (Fin N)) (ω : History N) :
    0 ≤ pass hN S ω ∧ pass hN S ω ≤ 1 := by
  unfold pass
  split
  · exact ⟨sub_nonneg.mpr (miss_range hN S).2,
      sub_le_self _ (miss_range hN S).1⟩
  · norm_num

theorem pass_empty (hN : 0 < N) (ω : History N) (hp : 0 < (doubling hN ∅).prob ω) :
    pass hN ∅ ω = 0 := by
  rw [pass,ite_eq_left (empty_stop hN ω hp),miss_empty,sub_self]

theorem pass_lower (hN : 0 < N) (S : Finset (Fin N)) (ht : 0 < S.card)
    (ω : History N) : 15 / 16 ≤ pass hN S ω := by
  unfold pass
  split
  · linarith only [miss_bound hN S ht]
  · norm_num

end Qatlib.Papers.AmpEstBrass00.MainResults.Basic
