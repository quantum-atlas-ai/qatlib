/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The classical repeated-sampling process at finite cutoffs

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Filter Finset
open scoped Topology

namespace Sampling
variable {n : ℕ} {p : Fin n → ℝ}

def next (p : Fin n → ℝ) (x : Fin n) (continuation : ℝ) :=
  ∑ i, p i * if i=x then 0 else continuation

/-- Probability of remaining active after t independent draws and checks. -/
def active (p : Fin n → ℝ) (x : Fin n) : ℕ → ℝ
  | 0 => 1
  | t+1 => next p x (active p x t)

/-- Expected number of samples actually taken with a hard cutoff.
Each sample is tested by one membership query. -/
def spent (p : Fin n → ℝ) (x : Fin n) : ℕ → ℝ
  | 0 => 0
  | t+1 => ∑ i, p i * (1 + if i=x then 0 else spent p x t)

theorem renew (hp : IsProbDist n p) (x : Fin n) (r : ℝ) :
    next p x r = (1-p x) * r := by
  have h (i : Fin n) : p i * (if i=x then 0 else r) =
      p i * r - if i=x then p x * r else 0 := by
    by_cases hi : i=x <;> simp [hi]
  simp only [next,h,sum_sub_distrib,← sum_mul,hp.2,sum_ite_eq',mem_univ,ite_true,sub_mul]

theorem remaining (hp : IsProbDist n p) (x : Fin n) (t : ℕ) :
    active p x t = (1-p x)^t := by
  induction t with
  | zero => simp [active]
  | succ t ih => rw [active,renew hp,ih,pow_succ']

theorem payment (hp : IsProbDist n p) (x : Fin n) (t : ℕ) :
    spent p x t = ∑ j ∈ range t, active p x j := by
  induction t with
  | zero => simp [spent]
  | succ t ih =>
    rw [spent]
    simp only [mul_add,mul_one,sum_add_distrib,hp.2]
    change 1 + next p x (spent p x t) = _
    rw [renew hp,ih,mul_sum,sum_range_succ']
    simp only [active,renew hp]
    rw [add_comm]

theorem geometric (hp : IsProbDist n p) {x : Fin n} (hx : 0 < p x) :
    HasSum (active p x) (1 / p x) := by
  have hu : p x ≤ 1 :=
    (single_le_sum (s := univ) (fun i _ => hp.1 i) (mem_univ _)).trans hp.2.le
  rw [funext (remaining hp x),one_div]
  simpa only [sub_sub_cancel] using
    hasSum_geometric_of_lt_one (sub_nonneg.mpr hu) (sub_lt_self _ hx)

theorem expected (hp : IsProbDist n p) {x : Fin n} (hx : 0 < p x) :
    Tendsto (spent p x) atTop (𝓝 (1 / p x)) := by
  rw [funext (payment hp x)]
  exact (geometric hp hx).tendsto_sum_nat

/-- A zero-mass target is never sampled. -/
theorem impossible (hp : IsProbDist n p) {x : Fin n} (hx : p x = 0) (t : ℕ) :
    active p x t = 1 ∧ spent p x t = t := by
  simp [payment hp,remaining hp,hx]

end Sampling

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
