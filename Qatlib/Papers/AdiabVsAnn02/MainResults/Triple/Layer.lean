/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Minimum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform approximation of each finite layer by the scalar potential
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Tracking Multiplicity
variable {w : ℕ}

/-- Diagonal entry of Eq. (13) in the normalization of Eq. (24). -/
def cost (q n w : ℕ) := scale n*cost13 q n w

/-- A uniform diagonal bound used for the physical cost observation. -/
def bound (q : ℕ) := 4*(q:ℝ)+6

/-- Error for either the diagonal cost or the layer kinetic estimate. -/
def error (q n : ℕ) := 4*√(1/(n:ℝ))+((4*((q:ℝ)+2)+6)/n)

/-- This error is nonnegative at every finite size. -/
theorem error_nonneg (q n : ℕ) : 0 ≤ error q n := by unfold error; positivity

/-- The exact problem diagonal is below the continuous leading term
with a uniform explicit lower error. -/
theorem cost_bounds (q : ℕ) (hn : 0 < n) (hw : w ≤ n) :
    cost q n w ∈ Set.Icc (gSym q (position n w)-error q n) (gSym q (position n w)) := by
  have he : cost q n w = gSym q (position n w)-scale n*correction q n w := by
    rw [cost,scaled_identity _ hn,scaledCost,position,scale]
    field_simp
    ring
  have hp : 0 ≤ scale n := by unfold scale; positivity
  have h₀ := correction_bounds q hw
  have h₁ : scale n*correction q n w ≤ 4*((q:ℝ)+2)/n := by
    apply (mul_le_mul_of_nonneg_left h₀.2 hp).trans_eq
    unfold scale
    field_simp
    ring
  have h₂ : 4*((q:ℝ)+2)/n ≤ error q n := by
    rw [error,add_div]
    exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right (by positivity))
  rw [he]
  exact ⟨sub_le_sub_left (h₁.trans h₂) _,sub_le_self _ (mul_nonneg hp h₀.1)⟩

/-- Larger penalties preserve every q=3 layer lower bound. -/
theorem cost_three (hq : 3 ≤ q) (hw : w ≤ n) : problemLayer n w ≤ cost q n w := by
  have h₁ : 0 ≤ ((n:ℝ)-w)*((n:ℝ)-w-1) := by
    rcases hw.eq_or_lt with h|h
    · rw [h]
      simp
    have hh : (w:ℝ)+1 ≤ n := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  have h₂ : (3:ℝ) ≤ q := by exact_mod_cast hq
  unfold cost problemLayer
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
  unfold cost13
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg (Nat.cast_nonneg w) h₁)]

/-- Observable range for every fixed admissible penalty. -/
theorem cost_range (hq : 3 ≤ q) (hn : 1000000 ≤ n) (hw : w ≤ n) :
    cost q n w ∈ Set.Icc (0:ℝ) (bound q) := by
  have hn' : 0 < n := by omega
  have hu := position_bounds hn' hw
  have h₀ := hu.1
  have h₁ := hu.2
  have h₂ := sub_nonneg.mpr h₁
  have h₃ : 1-position n w ≤ 1 := sub_le_self _ h₀
  refine ⟨(problem_bounds hn hw).1.trans (cost_three hq hw),?_⟩
  apply (cost_bounds q hn' hw).2.trans
  unfold gSym bound
  calc
    _ ≤ 4*(q:ℝ)*1*1^2 + 4*(1:ℝ)^2*1 + 4/3*(1:ℝ)^3 := by gcongr
    _ ≤ _ := by linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
