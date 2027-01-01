/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Distance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A small bounded phase with a prescribed local derivative
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}


open scoped Real

/-- A centered quadratic with derivative x. -/
def bowl (x : ℝ) := (x^2-1)/2

/-- The nearest-integer convention for wrapping the quadratic
phase into an interval of length δ. -/
def cell (δ x : ℝ) := bowl x / δ + 1/2

/-- A periodic reset in the value of the phase. The derivative
away from resets is unchanged. -/
def saw (δ x : ℝ) := bowl x - δ * ⌊cell δ x⌋

/-- The smooth detector vanishes exactly on reset locations. -/
def detector (δ x : ℝ) := Real.sin (cell δ x * π)

/-- Smoothness of the detector, including at the resets. -/
theorem detector_smooth (δ : ℝ) : ContDiff ℝ ∞ (detector δ) := by
  unfold detector cell bowl
  fun_prop

/-- Reset locations are precisely the integer levels. -/
theorem reset : detector δ x = 0 ↔ ∃ k : ℤ, cell δ x = k := by
  rw [detector,Real.sin_eq_zero_iff]
  exact exists_congr (fun k => ⟨fun h => mul_right_cancel₀ Real.pi_pos.ne' h.symm,
    fun h => congrArg (fun y : ℝ => y*π) h.symm⟩)

/-- The sawtooth has absolute height at most δ/2 everywhere. -/
theorem saw_le (hδ : 0 < δ) (x : ℝ) : |saw δ x| ≤ δ/2 := by
  have hl := (le_div_iff₀ hδ).mp
    (show (⌊cell δ x⌋:ℝ)-1/2 ≤ bowl x/δ from sub_le_iff_le_add.mpr (Int.floor_le _))
  have hr := (div_lt_iff₀ hδ).mp
    (show bowl x/δ < (⌊cell δ x⌋:ℝ)+1/2 by
      have h := Int.lt_floor_add_one (cell δ x)
      unfold cell at h ⊢
      linarith)
  unfold saw
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- Off the reset set the phase agrees locally with one
quadratic polynomial, with the same spatial derivative. -/
theorem smooth_cell (h : detector δ x ≠ 0) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 x, saw δ y = bowl y - c := by
  let k := ⌊cell δ x⌋
  have hl : (k:ℝ) < cell δ x := (Int.floor_le _).lt_of_ne
    (fun he => h (reset.mpr ⟨k,he.symm⟩))
  have hh : Continuous (cell δ) := by unfold cell bowl; fun_prop
  refine ⟨δ*k,?_⟩
  filter_upwards [hh.continuousAt.eventually (Ioo_mem_nhds hl (Int.lt_floor_add_one _))]
    with y hy
  rw [saw,Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩]

/-- The reset set is countable. It has at most two points for
each integer value of the quadratic detector argument. -/
theorem countable_resets (hδ : 0 < δ) : Set.Countable {x | detector δ x = 0} := by
  let r := fun k : ℤ => Real.sqrt (1+2*δ*((k:ℝ)-1/2))
  refine ((Set.countable_range r).union (Set.countable_range (fun k => -r k))).mono ?_
  intro x hx
  obtain ⟨k,hk⟩ := reset.mp hx
  have he : x^2 = 1+2*δ*((k:ℝ)-1/2) := by
    have hg := (div_eq_iff hδ.ne').mp (show bowl x/δ = (k:ℝ)-1/2 from eq_sub_of_add_eq hk)
    unfold bowl at hg
    nlinarith
  have hr : r k = |x| := by simp only [r,← he,Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with hp|hp
  · exact .inl ⟨k,hr.trans (abs_of_nonneg hp)⟩
  exact .inr ⟨k,by change -r k = x; rw [hr,abs_of_nonpos hp,neg_neg]⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
