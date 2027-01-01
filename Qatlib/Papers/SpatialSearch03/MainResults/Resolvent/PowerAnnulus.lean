/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Lower bounds on dyadic annuli for the lattice series

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- A doubling annulus contains at least r^d integer frequencies. -/
theorem power_annulus_card (hd : 0 < d) (r : ℕ) :
    (r:ℝ)^d ≤ (#(integerCube d (2*r) \ integerCube d r) : ℝ) := by
  have h : integerCube d r ⊆ integerCube d (2*r) := integerCube_mono (by omega)
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),integerCube_card,integerCube_card]
  push_cast
  rw [le_sub_iff_add_le]
  refine (pow_add_pow_le (Nat.cast_nonneg r) (by positivity) hd.ne').trans ?_
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) r]) d

/-- Each dyadic annulus has a fixed positive mass when d ≥ 2p. -/
theorem power_annulus_lower (hd : 2*p ≤ d) (h : 0 < d) (hr : 0 < r) :
    ((4*(d:ℝ))^p)⁻¹ ≤
      ∑ m ∈ integerCube d (2*r) \ integerCube d r, frequencyPower p m := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hl : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hd' : 0 < (d:ℝ) := by exact_mod_cast h
  calc
    _ = (r:ℝ)^(2*p) * ((4*(d:ℝ)*(r:ℝ)^2)^p)⁻¹ := by
      rw [mul_pow,pow_mul]
      field_simp
      simp only [mul_pow]
      ring
    _ ≤ ∑ _m ∈ integerCube d (2*r) \ integerCube d r,
        ((4*(d:ℝ)*(r:ℝ)^2)^p)⁻¹ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ hl hd).trans (power_annulus_card h r)) (by positivity)
    _ ≤ _ := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hm
      have hq := frequencySq_upper ha
      have hq' := frequencySq_lower hb
      have h0 : 0 < frequencySq m := lt_of_lt_of_le (by positivity) hq'
      push_cast at hq
      rw [frequencyPower,inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le (by linarith) _)

/-- At the critical dimension a doubling annulus also has a uniform upper
bound, giving the matching logarithmic upper rate for (39). -/
theorem power_annulus_upper (hd : d = 2*p) (hr : 0 < r) :
    ∑ m ∈ integerCube d (2*r) \ integerCube d r, frequencyPower p m ≤ 5^d := by
  have hp : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hq : 0 < (r:ℝ) := by positivity
  calc
    _ ≤ ∑ _m ∈ integerCube d (2*r) \ integerCube d r, ((r:ℝ)^d)⁻¹ := by
      refine sum_le_sum fun m hm => ?_
      have hl := frequencySq_lower (mem_sdiff.mp hm).2
      have ha : (r:ℝ)^2 ≤ frequencySq m := by linarith
      unfold frequencyPower
      rw [inv_pow,show ((r:ℝ)^d)⁻¹ = (((r:ℝ)^2)^p)⁻¹ by rw [hd,pow_mul]]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (sq_nonneg _) ha _)
    _ ≤ ((5:ℝ)*r)^d * ((r:ℝ)^d)⁻¹ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := card_le_card (sdiff_subset (s := integerCube d (2*r)) (t := integerCube d r))
      rw [integerCube_card] at h
      refine (Nat.cast_le.mpr h).trans ?_
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by rw [mul_pow]; field_simp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
