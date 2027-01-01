/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecularTerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A dimension-uniform summability criterion for the constants in (39)

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- The zero frequency contributes zero whenever the moment order is positive. -/
def frequencyPower (p : ℕ) (m : Frequency d) : ℝ := (frequencySq m)⁻¹ ^ p

/-- Each inverse power is nonnegative. -/
theorem frequencyPower_nonneg (p : ℕ) (m : Frequency d) : 0 ≤ frequencyPower p m :=
  pow_nonneg (inv_nonneg.mpr (frequencySq_nonneg m)) _

/-- Doubling an integer cube costs at most a constant over its initial radius
when the dimension is strictly smaller than twice the moment order. -/
theorem power_annulus (hd : d < 2*p) (hr : 0 < r) :
    ∑ m ∈ integerCube d (2*r) \ integerCube d r, frequencyPower p m ≤ 5^d / (r:ℝ) := by
  have hp : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hq : 0 < (r:ℝ) := by positivity
  calc
    _ ≤ ∑ _m ∈ integerCube d (2*r) \ integerCube d r, ((r:ℝ)^(2*p))⁻¹ := by
      refine sum_le_sum fun m hm => ?_
      have hl := frequencySq_lower (mem_sdiff.mp hm).2
      have ha : (r:ℝ)^2 ≤ frequencySq m := by linarith
      unfold frequencyPower
      rw [inv_pow,pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (sq_nonneg _) ha _)
    _ ≤ ((5:ℝ)*r)^d * ((r:ℝ)^(2*p))⁻¹ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := card_le_card (sdiff_subset (s := integerCube d (2*r)) (t := integerCube d r))
      rw [integerCube_card] at h
      refine (Nat.cast_le.mpr h).trans ?_
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by
      rw [mul_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hq,
        mul_assoc,← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hd) (by positivity)

/-- Dyadic summation with the remainder at the outer cube retained. -/
theorem power_doubling (hd : d < 2*p) (hr : 0 < r) (k : ℕ) :
    (∑ m ∈ integerCube d (2^k*r), frequencyPower p m) +
      2*5^d / ((2^k*r : ℕ) : ℝ) ≤
      (∑ m ∈ integerCube d r, frequencyPower p m) + 2*5^d / (r:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := power_annulus hd (r:=2^k*r) (by positivity)
    have hi : 2^k*r ≤ 2*(2^k*r) := by omega
    rw [sum_sdiff_eq_sub (integerCube_mono hi)] at he
    rw [pow_succ',mul_assoc,Nat.cast_mul (2:ℕ),Nat.cast_ofNat]
    have eq : (2:ℝ)*5^d / (2*((2^k*r : ℕ) : ℝ)) = 5^d / ((2^k*r : ℕ) : ℝ) := by ring
    rw [eq]
    rw [mul_div_assoc] at ih
    linarith

/-- A finite test set is contained in a sufficiently large dyadic cube.
The bound has no dependence on the test set. -/
theorem power_finite (hd : d < 2*p) (hr : 0 < r) (S : Finset (Frequency d)) :
    ∑ m ∈ S, frequencyPower p m ≤
      (∑ m ∈ integerCube d r, frequencyPower p m) + 2*5^d / (r:ℝ) := by
  obtain ⟨s,_,hs⟩ := integerCube_cover S
  have hl : s ≤ 2^s*r :=
    (Nat.lt_two_pow_self (n:=s)).le.trans (Nat.le_mul_of_pos_right _ hr)
  have h := hs.trans (integerCube_mono hl)
  exact (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => frequencyPower_nonneg _ _)).trans
    ((le_add_of_nonneg_right (by positivity)).trans (power_doubling hd hr s))

/-- The lattice series of (39) converges for every d < 2p. -/
theorem frequencyPower_summable (hd : d < 2*p) : Summable (frequencyPower (d:=d) p) :=
  summable_of_sum_le (frequencyPower_nonneg p) (power_finite hd zero_lt_one)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
