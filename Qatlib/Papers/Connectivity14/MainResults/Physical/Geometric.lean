/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Walk
public import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expected time under independent restarts

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- Tail-sum formula for the number of independent trials until success.
Term k is the probability that another trial is needed after k failures.
We use this quantity only for 0 < p ≤ 1. -/
def trialsNeeded (p : ℝ) := ∑' k : ℕ, (1-p)^k

/-- Expected evolution time as a sum of costs weighted by their
probabilities of being incurred. -/
def expected (p t : ℝ) := ∑' k : ℕ, t*(1-p)^k

/-- Exact tail-sum calculation. -/
theorem mean_trials {p : ℝ} (hp : 0 < p) (hq : p ≤ 1) : trialsNeeded p = 1/p := by
  rw [trialsNeeded,tsum_geometric_of_lt_one (sub_nonneg.mpr hq) (by linarith),
    sub_sub_cancel,one_div]

/-- The mean time for fixed per-trial duration. -/
theorem mean_time {p : ℝ} (hp : 0 < p) (hq : p ≤ 1) (t : ℝ) : expected p t = t/p := by
  rw [expected,tsum_mul_left,← trialsNeeded,mean_trials hp hq,mul_one_div]

/-- At one-shot probability above 1/4, the expectation lies between
one and four single-run durations. -/
theorem bracket {p : ℝ} (hp : 1/4 ≤ p) (hq : p ≤ 1) (ht : 0 ≤ t) :
    t ≤ expected p t ∧ expected p t ≤ 4*t := by
  have h : 0 < p := by linarith
  rw [mean_time h hq,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> nlinarith

/-- If one-shot success tends to a positive limit, the expected number
of trials approaches its reciprocal. -/
theorem mean_limit {p : ℕ → ℝ} (hx : 0 < x) (h : Tendsto p atTop (𝓝 x))
    (hu : ∀ᶠ m in atTop, p m ≤ 1) :
    Tendsto (fun m => trialsNeeded (p m)) atTop (𝓝 (1/x)) := by
  have hr := (tendsto_const_nhds (x:=(1:ℝ))).div h hx.ne'
  exact hr.congr' ((hu.and (h.eventually_const_lt hx)).mono
    fun m hm => (mean_trials hm.2 hm.1).symm)

/-- In this regime the expected time has the same asymptotic order as
the evolution time of one run. -/
theorem mean_order {p t f : ℕ → ℝ} (hp : ∀ᶠ m in atTop, 1/4 ≤ p m ∧ p m ≤ 1)
    (ht : ∀ m, 0 ≤ t m) (hf : Asymptotics.IsTheta atTop t f) :
    Asymptotics.IsTheta atTop (fun m => expected (p m) (t m)) f := by
  suffices he : Asymptotics.IsTheta atTop (fun m => expected (p m) (t m)) t from he.trans hf
  constructor
  · refine Asymptotics.IsBigO.of_bound 4 (hp.mono fun m h => ?_)
    obtain ⟨ha,hb⟩ := bracket h.1 h.2 (ht m)
    rw [Real.norm_of_nonneg ((ht m).trans ha),Real.norm_of_nonneg (ht m)]
    exact hb
  · refine Asymptotics.IsBigO.of_bound 1 (hp.mono fun m h => ?_)
    have ha := (bracket h.1 h.2 (ht m)).1
    rw [Real.norm_of_nonneg (ht m),Real.norm_of_nonneg ((ht m).trans ha),one_mul]
    exact ha

end Qatlib.Papers.Connectivity14.MainResults.Physical
