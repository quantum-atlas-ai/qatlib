/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Budget

@[expose] public section

/-!
# A regular choice of the per-segment time and precision scales
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Ordinary

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Label)
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (width width_bound denseCost binary_size space_eq)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (ports)

variable {m q b h k u a n : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit
  (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (allowance slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Native (factor)

variable {s t τ ε : ℝ}

/-- For short physical times retain at least one unit of overhead. -/
def scale (τ : ℝ) := max 1 τ

/-- A bounded target precision, making the iterated logarithm positive. -/
def accuracy (ε : ℝ) := min ε 2 / 8

/-- Common allowance determined by a unit-time comparison schedule. -/
def budget (τ ε : ℝ) :=
  allowance (segments 1 1) (accuracy ε / scale τ)

theorem time_ge (τ : ℝ) : 1 ≤ scale τ := le_max_left _ _

theorem time_pos (τ : ℝ) : 0 < scale τ := zero_lt_one.trans_le (time_ge τ)

theorem precision_pos (he : 0 < ε) : 0 < accuracy ε := by
  unfold accuracy
  positivity

theorem bounded (τ : ℝ) (he : 0 < ε) :
    0 < accuracy ε / scale τ ∧ accuracy ε / scale τ ≤ 1/4 := by
  have hp := precision_pos he
  have ha : accuracy ε ≤ 1/4 := by
    rw [accuracy]
    linarith only [min_le_right ε (2:ℝ)]
  exact ⟨div_pos hp (time_pos τ),(div_le_self hp.le (time_ge τ)).trans ha⟩

theorem short (s t : ℝ) : (segments s t : ℝ) ≤ 4*scale (t*s) := by
  have hv : segments s t ≤ segments 1 (scale (t*s)) := by
    unfold segments
    apply Nat.succ_le_succ
    apply Nat.ceil_mono
    rw [mul_one]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (Real.log_pos one_lt_two).le
  refine (Nat.cast_le.mpr hv).trans ?_
  simpa only [mul_one] using (Native.segment_count (s:=1) (t:=scale (t*s))
    (by simpa only [mul_one] using time_ge (t*s)))

theorem budget_bounds (τ : ℝ) (he : 0 < ε) :
    0 < budget τ ε ∧ budget τ ε ≤ accuracy ε / scale τ := by
  have hp := (bounded τ he).1
  have hk := segments_pos 1 1
  refine ⟨Truncation.allowance_pos hk hp,?_⟩
  exact (div_le_self (le_min hp.le zero_le_one)
    (show (1:ℝ) ≤ segments 1 1 by exact_mod_cast hk)).trans (min_le_left _ _)

/-- The target fed to the actual Euler program can be tightened so
every segment has exactly the comparison allowance. -/
theorem adjust (s t : ℝ) (he : 0 < ε) :
    let k := segments s t
    let a := budget (t*s) ε
    0 < k*a ∧ k*a ≤ ε ∧ allowance k (k*a) = a := by
  intro k a
  have hk : 0 < (k:ℝ) := by exact_mod_cast segments_pos s t
  have ha : 0 < a := (budget_bounds _ he).1
  have hh : k*a ≤ 4*accuracy ε := by
    refine (mul_le_mul (short s t) (budget_bounds (t*s) he).2 ha.le
      (by have := time_pos (t*s); positivity)).trans_eq ?_
    rw [mul_assoc,mul_div_cancel₀ _ (time_pos _).ne']
  rw [accuracy] at hh
  have hu : k*a ≤ 1 := by linarith only [hh,min_le_right ε (2:ℝ)]
  refine ⟨mul_pos hk ha,by linarith only [hh,min_le_left ε (2:ℝ),he],?_⟩
  rw [allowance,min_eq_left hu,mul_div_cancel_left₀ _ hk.ne']

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
