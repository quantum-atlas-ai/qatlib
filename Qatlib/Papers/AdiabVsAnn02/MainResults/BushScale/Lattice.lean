/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moving coordinates for two disjoint trial windows
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Width of the interior fluctuations measured in integer grid steps. -/
def steps (D : ℕ → ℝ) (n : ℕ) := N n*width n (D n)

/-- Exact coordinate of a layer index difference. -/
theorem steps_coord (hd : 0 < D n) (A : ℕ → ℝ) (I J : ℕ → ℕ) :
    ((J n:ℝ)-I n)/steps D n = coord D A I n-coord D A J n := by
  rw [steps,div_eq_iff (mul_pos (size_pos n) (width_pos n hd)).ne',mul_comm,
    coord_difference hd]

/-- A bounded number of steps in width units preserves bounded displacement. -/
theorem nearby (h : Scale U D) (hi : Limited U (coord D A I))
    (hj : Limited U (fun n => ((J n:ℝ)-I n)/steps D n)) :
    Limited U (coord D A J) := by
  apply (hi.sub hj).congr
  filter_upwards [h.positive] with n hd
  rw [steps_coord hd A,sub_sub_cancel]

/-- The trial windows centered at the rounded well and two radii to its right
fit inside the physical interval at all sufficiently large sizes. -/
theorem windows_fit (h : Scale U D) (ha : Tendsto A U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ n in U, radius n (D n) ≤ center n (A n) ∧
      center n (A n)+3*radius n (D n) ≤ n := by
  have he := h.fraction.const_mul 3
  rw [mul_zero] at he
  filter_upwards [h.fits ha hu,he.eventually_lt ha hu.1,
    ha.eventually (gt_mem_nhds hu.2)] with n hn hl hr
  refine ⟨hn.1,Nat.le_of_lt_succ ?_⟩
  have ht : (↑(center n (A n)+3*radius n (D n):ℕ):ℝ) < ↑(n+1:ℕ) := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,← N,Nat.cast_mul,Nat.cast_ofNat,center]
    rw [← mul_div_assoc,div_lt_iff₀ (size_pos n)] at hl
    linarith only [hl,Nat.floor_le (mul_pos (size_pos n) (sub_pos.mpr hr)).le]
  exact_mod_cast ht

/-- Every moving row used by either trial has bounded displacement. -/
theorem window_near (h : Scale U D) (ha : Tendsto A U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : ∀ᶠ n in U, center n (A n)-radius n (D n) ≤ I n ∧
      I n ≤ center n (A n)+3*radius n (D n)) : Limited U (coord D A I) := by
  have hh := limited (h.centered ((ha.eventually (gt_mem_nhds hu.2)).mono fun _ hn => hn.le))
  apply nearby (I := fun n => center n (A n)) h hh
  apply ((fixed U 3).mul (limited h.rounded)).le
  filter_upwards [hi,h.positive] with n hn hd
  have he : (I n:ℝ) ≤ center n (A n)+3*(radius n (D n):ℝ) := by exact_mod_cast hn.2
  have hl : (center n (A n):ℝ) ≤ I n+(radius n (D n):ℝ) := by
    have := hn.1
    exact_mod_cast (show center n (A n) ≤ I n+radius n (D n) by omega)
  have hp := mul_pos (size_pos n) (width_pos n hd)
  rw [steps,abs_div,abs_of_pos hp,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  exact abs_le.mpr ⟨by linarith only [hl,Nat.cast_nonneg (α := ℝ) (radius n (D n))],
    by linarith only [he]⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
