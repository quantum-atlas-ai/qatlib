/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Allocating the two sides of a spin edge in the neighborhood of the second well
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- A small linear tilt of the binomial reference ratio. -/
def adjust (p u : ℝ) := 1+(u-p)/10

/-- Portion of a forward edge charged to the site on its left. -/
def forward (s p u h : ℝ) := 2*(1-s)*fraction h*(1-u)*p*adjust p u/spread p

/-- Portion of a backward edge charged to the site on its right. -/
def backward (s p u h : ℝ) := 2*(1-s)*fraction h*u*(1-p)/(spread p*adjust p (u-h))

/-- The adjusted factor is positive on the entire physical grid. -/
theorem adjust_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) (hu : -1 ≤ u) : 0 < adjust p u := by
  unfold adjust
  linarith only [hp.2,hu]

/-- Exact conversion of the finite correction to inverse size. -/
theorem fraction_eq (n : ℕ) : fraction (1/(n:ℝ)) = factor n := by
  unfold fraction factor
  ring

/-- Physical bond square in terms of the current position. -/
theorem bond_square (hn : 0 < n) (hi : i ≤ n) (s : ℝ) :
    nextBond n i s^2 =
      (2*(1-s)*factor n)^2*((position n i+1/(n:ℝ))*(1-position n i)) := by
  have hh := Tracking.position_bounds hn hi
  rw [next_position hn,mul_pow,sq_sqrt (mul_nonneg
    (add_nonneg hh.1 (by positivity)) (sub_nonneg.mpr hh.2))]

/-- The product on a physical edge is unchanged by the tilt. -/
theorem allocation_product (hp : p ∈ Set.Ioo (0:ℝ) 1) (hn : 0 < n) (hi : i ≤ n) (s : ℝ) :
    forward s p (position n i) (1/n)*backward s p (position n (i+1)) (1/n) =
    nextBond n i s^2 := by
  have hh := Tracking.position_bounds hn hi
  have ht := (adjust_pos hp (show -1 ≤ position n i by linarith only [hh.1])).ne'
  have hr := (spread_pos hp).ne'
  rw [bond_square hn hi,forward,backward,fraction_eq,position_step,add_sub_cancel_right]
  field_simp
  rw [spread_sq hp]
  ring

/-- Both allocations on an actual edge are nonnegative. -/
theorem allocation_nonneg (hp : p ∈ Set.Ioo (0:ℝ) 1) (hn : 1000000 ≤ n)
    (hi : i < n) (hs : s < 1) :
    0 ≤ forward s p (position n i) (1/n) ∧ 0 ≤ backward s p (position n (i+1)) (1/n) := by
  have hh := Tracking.position_bounds (by omega : 0 < n) hi.le
  have hs' := sub_pos.mpr hs
  have hl := sub_nonneg.mpr hh.2
  have hc := hh.1
  have hf : 0 < factor n := lt_of_lt_of_le (by norm_num) (Tracking.factor_bounds hn).1
  have hr := spread_pos hp
  have ht := adjust_pos hp (show -1 ≤ position n i by linarith only [hh.1])
  have h₀ := hp.1
  have h₁ := sub_pos.mpr hp.2
  rw [forward,backward,fraction_eq,position_step,add_sub_cancel_right]
  constructor <;> positivity

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
