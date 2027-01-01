/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.PeakLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adjacent positions and uniform differences of a differentiable primitive
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- The sampling map preserves order. -/
theorem position_mono (n : ℕ) : Monotone (position n) :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

/-- The positive mesh size gives strict ordering. -/
theorem position_strict (hn : 0 < n) : StrictMono (position n) :=
  fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by positivity)

/-- Exact change in position between neighboring rows. -/
theorem position_step (n i : ℕ) : position n (i+1) = position n i+1/(n:ℝ) := by
  rw [position,position,Nat.cast_succ,add_div]

/-- One grid step to the right has the same macroscopic limit. -/
theorem right_limit (hl : l ≤ atTop) (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => position n (I n+1)) l (𝓝 u) := by
  simp only [position_step]
  simpa only [add_zero] using! hu.add (mesh hl 1)

/-- A strictly positive limiting weight eventually has a previous neighbor. -/
theorem interior_left (hp : 0 < u) (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    ∀ᶠ n in l, 0 < I n := by
  filter_upwards [hu.eventually (lt_mem_nhds hp)] with n h
  by_contra! hh
  simp [position,Nat.eq_zero_of_le_zero hh] at h

/-- A limiting weight below one eventually has a next neighbor. -/
theorem interior_right (hl : l ≤ atTop) (hp : u < 1)
    (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) : ∀ᶠ n in l, I n < n := by
  filter_upwards [hu.eventually (gt_mem_nhds hp),(eventually_ge_atTop 1).filter_mono hl] with n h hn
  have hh : (I n:ℝ)/n < 1 := h
  rw [div_lt_one (by positivity)] at hh
  exact_mod_cast hh

/-- One grid step to the left has the same limit at each interior point. -/
theorem left_limit (hl : l ≤ atTop) (hp : 0 < u)
    (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => position n (I n-1)) l (𝓝 u) := by
  have hh := hu.sub (mesh hl 1)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [interior_left hp hu] with n hin
  have he := position_step n (I n-1)
  rw [Nat.sub_add_cancel hin] at he
  change position n (I n)-1/(n:ℝ) = _
  rw [he,add_sub_cancel_right]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
