/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FirstShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A summable majorant for the low-dimensional series

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}


/-- Explicit tails for the unnormalized sum in (39) when j = 2. -/
def fourthTail (d r : ℕ) : ℝ := if d = 2 then 4 / (r:ℝ)^2 else 26 / (r:ℝ)

/-- Contribution from one layer of the integer cube, bounded by its exact
cardinality times the maximum of the summand on the layer. -/
theorem inverseFourth_layer (d r : ℕ) :
    ∑ m ∈ integerShell d r, inverseFourth m ≤
      ((2*((r:ℝ)+1)+1)^d - (2*(r:ℝ)+1)^d) / ((r:ℝ)+1)^4 := by
  calc
    _ ≤ ∑ _m ∈ integerShell d r, 1/((r:ℝ)+1)^4 := by
      refine sum_le_sum fun m hm => ?_
      have h := frequencySq_lower (mem_sdiff.mp hm).2
      have hp : 0 < ((r:ℝ)+1)^2 := by positivity
      refine (pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans h)) (inv_anti₀ hp h) 2).trans_eq ?_
      rw [inv_pow,← pow_mul,one_div]
    _ = _ := by rw [sum_const,nsmul_eq_mul,integerShell_card];ring

theorem shell_card_upper (hd : d ≤ 3) (x : ℝ) (hx : 0 ≤ x) :
    (2*(x+1)+1)^d - (2*x+1)^d ≤ 26 * (x+1)^2 := by
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> nlinarith [sq_nonneg x]

theorem inverseFourth_step (hd : d ≤ 3) (hr : 0 < r) :
    ∑ m ∈ integerShell d r, inverseFourth m ≤ fourthTail d r - fourthTail d (r+1) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  refine (inverseFourth_layer d r).trans ?_
  by_cases hh : d = 2
  · subst d
    simp only [fourthTail,ite_true,Nat.cast_add,Nat.cast_one]
    rw [show (2*((r:ℝ)+1)+1)^2 - (2*(r:ℝ)+1)^2 = 8*((r:ℝ)+1) by ring]
    field_simp
    nlinarith
  · simp only [fourthTail,ite_eq_right hh,Nat.cast_add,Nat.cast_one]
    apply (div_le_div_of_nonneg_right (shell_card_upper hd (r:ℝ) hp.le)
      (by positivity : (0:ℝ) ≤ ((r:ℝ)+1)^4)).trans
    field_simp
    nlinarith

/-- A finite-sum estimate whose error vanishes as the inner cube grows. -/
theorem fourth_cube_difference (hd : d ≤ 3) (hr : 0 < r) {s : ℕ} (hs : r ≤ s) :
    ∑ m ∈ integerCube d s, inverseFourth m + fourthTail d s ≤
      ∑ m ∈ integerCube d r, inverseFourth m + fourthTail d r := by
  induction s, hs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    have h := inverseFourth_step hd (hr.trans_le hs)
    rw [integerShell,sum_sdiff_eq_sub (integerCube_mono (Nat.le_succ _))] at h
    linarith

/-- A bound for every finite partial sum, retaining an arbitrary inner cube. -/
theorem fourth_finite_bound (hd : d ≤ 3) (hr : 0 < r) (S : Finset (Frequency d)) :
    ∑ m ∈ S, inverseFourth m ≤ ∑ m ∈ integerCube d r, inverseFourth m + fourthTail d r := by
  obtain ⟨s,_,hs⟩ := integerCube_cover S
  have h : S ⊆ integerCube d (max r s) := hs.trans (integerCube_mono (le_max_right _ _))
  have hp : 0 ≤ fourthTail d (max r s) := by unfold fourthTail;split <;> positivity
  exact (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => inverseFourth_nonneg _)).trans
    ((le_add_of_nonneg_right hp).trans (fourth_cube_difference hd hr (le_max_left _ _)))

theorem inverseFourth_summable (hd : d ≤ 3) :
    Summable (inverseFourth (d:=d)) :=
  summable_of_sum_le (fun m => inverseFourth_nonneg m) (fourth_finite_bound hd zero_lt_one)

theorem inverseFourth_total (hd : d ≤ 3) :
    ∑' m : Frequency d, inverseFourth m ≤
      ((3:ℝ)^d - 1 + 6*d)/4 + fourthTail d 1 := by
  have h := (inverseFourth_summable hd).tsum_le_of_sum_le
    (fourth_finite_bound hd zero_lt_one)
  have hu := first_shell_bound d
  rw [integerShell,sum_sdiff_eq_sub (integerCube_mono (Nat.le_succ _)),
    integerCube_zero,sum_singleton,inverseFourth_zero,sub_zero] at hu
  exact h.trans (add_le_add_left hu _)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
