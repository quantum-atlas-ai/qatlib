/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecularLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Divergence of the first reciprocal sum in dimensions two and three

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


/-- One annulus contains at least r² points. Keeping the coarse bound
uniform in d suffices for surjectivity of the secular response. -/
theorem annulus_card (hd : 2 ≤ d) (hu : d ≤ 3) (r : ℕ) :
    (r:ℝ)^2 ≤ (#(integerCube d (2*r) \ integerCube d r) : ℝ) := by
  have h : integerCube d r ⊆ integerCube d (2*r) := integerCube_mono (by omega)
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),integerCube_card,integerCube_card]
  push_cast
  have hd' : d = 2 ∨ d = 3 := by omega
  rcases hd' with rfl|rfl <;> nlinarith [Nat.cast_nonneg (α:=ℝ) r,sq_nonneg (r:ℝ),show (0:ℝ) ≤ (r:ℝ)^3 by positivity]

theorem frequencySq_on_annulus (hd : d ≤ 3) {m : Frequency d}
    (hm : m ∈ integerCube d (2*r) \ integerCube d r) :
    0 < frequencySq m ∧ frequencySq m ≤ 12*(r:ℝ)^2 := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hm
  have hl := frequencySq_lower hb
  have hu := frequencySq_upper ha
  have hh : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  push_cast at hu
  have hw := mul_le_mul_of_nonneg_right hh (sq_nonneg (r:ℝ))
  exact ⟨lt_of_lt_of_le (by positivity) hl,by nlinarith⟩

theorem annulus_budget (hd : 2 ≤ d) (hu : d ≤ 3) (hr : 0 < r) :
    1/12 ≤ ∑ m ∈ integerCube d (2*r) \ integerCube d r, (frequencySq m)⁻¹ := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have h := annulus_card hd hu r
  calc
    _ = (r:ℝ)^2 * (12*(r:ℝ)^2)⁻¹ := by field_simp
    _ ≤ ∑ _m ∈ integerCube d (2*r) \ integerCube d r, (12*(r:ℝ)^2)⁻¹ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := sum_le_sum fun _ hm =>
      inv_anti₀ (frequencySq_on_annulus hu hm).1 (frequencySq_on_annulus hu hm).2

/-- For any prescribed magnitude there is a finite cube that exceeds it. -/
theorem dyadic_reciprocals (hd : 2 ≤ d) (hu : d ≤ 3) (k : ℕ) :
    (k:ℝ)/12 ≤ ∑ m ∈ integerCube d (2^k), (frequencySq m)⁻¹ := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_div]
    exact sum_nonneg fun m _ => inv_nonneg.mpr (frequencySq_nonneg m)
  | succ k ih =>
    have h := annulus_budget hd hu (r:=2^k) (by positivity)
    rw [sum_sdiff_eq_sub (integerCube_mono (show 2^k ≤ 2*2^k by omega))] at h
    rw [pow_succ',Nat.cast_add,Nat.cast_one]
    linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
