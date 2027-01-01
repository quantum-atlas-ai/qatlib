/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Phases
public import Qatlib.Papers.OrderedInsert99.MainResults.Exact
public import Qatlib.Papers.OrderedInsert99.MainResults.GreedyAlgorithm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The greedy algorithm as an actual invariant phase schedule
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)
open Momentum

variable {n k j : ℕ}


/-- Greedy amplitudes after making all occupied modes nonnegative. -/
def value (n : ℕ) : ℕ → Idx n → ℝ
  | 0, p => if p.val = 0 then 1 else 0
  | t+1, p => ‖queryStep n (fun q => (value n t q:ℂ)) p‖

/-- The state of the greedy algorithm at stage t. -/
def wave (n t : ℕ) (p : Idx n) : ℂ := value n t p

/-- Actual momentum phases, including a choice at zero amplitudes. -/
def schedule (n t : ℕ) (p : Idx n) : ℝ :=
  let z := queryStep n (wave n (t-1)) p
  Complex.arg ((‖z‖:ℂ) / z)

theorem nonneg (n t : ℕ) (p : Idx n) : 0 ≤ value n t p := by
  cases t with
  | zero => rw [value]; split <;> norm_num
  | succ t => exact norm_nonneg _

theorem wave_norm (n t : ℕ) (p : Idx n) : ‖wave n t p‖ = value n t p := by
  simp [wave, abs_of_nonneg (nonneg n t p)]

theorem step (n t : ℕ) (p : Idx n) :
    value n (t+1) p = ‖queryStep n (wave n t) p‖ := by rw [value]; rfl

theorem evolves (n t : ℕ) : psi n (schedule n) t = wave n t := by
  induction t with
  | zero =>
    ext p : 1
    by_cases hp : p.val = 0 <;> simp [psi, startState, wave, value, hp]
  | succ t ih =>
    rw [psi, ih]
    ext p : 1
    change exp _ * queryStep n (wave n t) p = (value n (t+1) p:ℂ)
    rw [step]
    exact phase_ratio (by simp)

variable [NeZero n]

theorem active (n t : ℕ) [NeZero n] : Supported t (wave n t) := by
  rw [← evolves]
  exact psi_supported _ _

theorem inactive (t : ℕ) (p : Idx n) (hp : p.val%2 ≠ t%2) : value n t p = 0 := by
  rw [← wave_norm, active n t p hp, norm_zero]

theorem energy (n t : ℕ) [NeZero n] : ∑ p, value n t p ^ 2 = 1 := by
  have he := psi_norm (n := n) (schedule n) t
  simpa only [evolves, Complex.normSq_eq_norm_sq, wave_norm] using he

theorem upper (n t : ℕ) [NeZero n] (p : Idx n) : value n t p ≤ 1 := by
  have h := single_le_sum (f := fun q => value n t q ^ 2)
    (fun q _ => sq_nonneg _) (mem_univ p)
  rw [energy] at h
  nlinarith

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
