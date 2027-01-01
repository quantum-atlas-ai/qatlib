/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieOutcome
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The location quantifier after Eq. (27)

A single minimizer left of one half satisfies the existential
wording on p. 8. This does not contradict the result under the
stronger condition that every minimizer is on the left. The
upper bound on the time to follow the entire Gibbs path also
addresses the success criterion on p. 3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Barrier Filter Set
open scoped Topology

/-- Simultaneous form of the tied-minimum counterexample.
The order-one remainder selects a unique right optimizer. For each
positive tolerance, all sufficiently large sizes meet it at all
steps for all bounded tests and return an optimizer with high
probability. The proposal count is exactly the fifth power. -/
theorem counterexample :
    Expansion cost 1 profile ∧ Continuous profile ∧
    (∃ a ∈ Icc (0:ℝ) 1, a < 1/2 ∧ IsMinOn profile (Icc (0:ℝ) 1) a) ∧
    IsMinOn profile (Icc (0:ℝ) 1) 1 ∧ ¬ LeftMinima profile ∧
    (∃ d : ℝ, d < 0 ∧ HasDerivAt profile d (1/2)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Cooled (schedule n (n^5)) ∧ (schedule n (n^5)).length = n^5 ∧
      bath n (n^5) = .frozen ∧
      (∀ t ≤ n^5, ∀ f : Bits n → ℝ, Payoff f →
        |actual n t f-gibbs n (bath n t) f| < ε) ∧
      1-ε < actual n (n^5) win ∧ 1-ε < success cost n (schedule n (n^5)) := by
  refine ⟨expansion,continuous,⟨0,⟨le_rfl,zero_le_one⟩,by norm_num,minima.1⟩,
    minima.2.1,minima.2.2,⟨-1,by norm_num,slope⟩,fun ε hε => ?_⟩
  have h : 1-ε < 1 := sub_lt_self _ hε
  filter_upwards [eventually_ge_atTop 1,all_steps hε,terminal.eventually (lt_mem_nhds h),
    visits.eventually (lt_mem_nhds h)] with n hn ha hu hv
  exact ⟨cooling hn le_rfl,length _ _,last hn,ha,hu,hv⟩

/-- A universal vanishing result for polynomial uniform-site
schedules cannot follow from just one left minimizer, even if
continuity and uniformity of the remainder are imposed. -/
theorem existential_failure_false :
    ¬ (∀ (H : ℕ → ℕ → ℝ) (g : ℝ → ℝ), Expansion H 1 g → Continuous g →
      (∃ a ∈ Icc (0:ℝ) 1, a < 1/2 ∧ IsMinOn g (Icc (0:ℝ) 1) a) →
      (∃ d : ℝ, d < 0 ∧ HasDerivAt g d (1/2)) →
      ∀ l : ℕ → List Bath, (∀ n, Cooled (l n)) → (∀ n, (l n).length ≤ n^5) →
        Tendsto (fun n => success H n (l n)) atTop (𝓝 0)) := by
  intro h
  have hc (n : ℕ) : Cooled (schedule n (n^5)) := by
    cases n with
    | zero => simp [schedule,Cooled]
    | succ n => exact cooling (by omega) le_rfl
  have hz := h cost profile expansion continuous counterexample.2.2.1
    ⟨-1,by norm_num,slope⟩ (fun n => schedule n (n^5)) hc (fun _ => (length _ _).le)
  exact zero_ne_one (tendsto_nhds_unique hz visits)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
