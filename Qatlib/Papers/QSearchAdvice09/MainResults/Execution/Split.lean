/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separate scale bounds on the head and tail of the cost sum

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior
open Strategy.Unknown
variable {k : ℝ} {m n : ℕ}

theorem weighted (hp : IsProbDist n (powerLawProb k n)) (hn : 1 ≤ n) (x : Fin n) :
    powerLawProb k n x * expense n (powerLawProb k n x) (algorithm n) ≤
    253 * Real.sqrt (powerLawProb k n x) := by
  let y := powerLawProb k n x
  have h : 0 < y := positive hn k x
  have hu : y ≤ 1 := point hp x
  have hs : y ≤ Real.sqrt y := by
    have h1 := Real.sqrt_le_one.mpr hu
    nlinarith [Real.sq_sqrt h.le,Real.sqrt_nonneg y]
  have hl := (individual hp x).2.2 h
  have hc : expense n y (algorithm n) ≤ 3 * (83 / Real.sqrt y + 4/3) :=
    hl.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  calc
    _ ≤ y * (3 * (83 / Real.sqrt y + 4/3)) := mul_le_mul_of_nonneg_left hc h.le
    _ = 249 * (y / Real.sqrt y) + 4*y := by ring
    _ ≤ _ := by rw [div_sqrt_self y h];change _ ≤ 253 * Real.sqrt y;linarith

theorem base (hk : k < 0) (hn : 1 ≤ n) (x : Fin n) :
    powerLawProb k n x ≤ ((x.val:ℝ)+1)^k := by
  have h := one_le_sumPow_of_neg hk hn
  rw [← powerLawMass_eq_sumPow] at h
  exact div_le_self (by positivity) h

/-- The integer split need not coincide with the probability threshold.
The head uses the advice bound and the tail uses deterministic truncation. -/
theorem split (hk : k < 0) (hn : 1 ≤ n) (hm : m ≤ n) :
    T k n ≤ 253 * sumPow (k/2) m +
      159 * Real.sqrt n * (sumPow k n - sumPow k m) := by
  let y := fun i : ℕ => ((i:ℝ)+1)^k / powerLawMass k n
  let f := fun i => y i * expense n (y i) (algorithm n)
  have he : T k n = ∑ i ∈ range n, f i := by
    exact Fin.sum_univ_eq_sum_range f n
  have hp := law hn k
  rw [he]
  have hh (i : ℕ) (hi : i < n) : f i ≤ 253 * ((i:ℝ)+1)^(k/2) := by
    let x : Fin n := ⟨i,hi⟩
    have hx := Real.sqrt_le_sqrt (base hk hn x)
    refine (weighted hp hn x).trans (mul_le_mul_of_nonneg_left (hx.trans ?_) (by norm_num))
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),show k*(1/2) = k/2 by ring]
  have ht (i : ℕ) (hi : i < n) : f i ≤ 159 * Real.sqrt n * ((i:ℝ)+1)^k := by
    let x : Fin n := ⟨i,hi⟩
    rw [mul_comm (159 * Real.sqrt n)]
    exact mul_le_mul (base hk hn x) (individual hp x).2.1
      (individual hp x).1 (by positivity)
  have h := split_sum hm hh ht
  simp only [← mul_sum,← mul_sub] at h
  exact h

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
