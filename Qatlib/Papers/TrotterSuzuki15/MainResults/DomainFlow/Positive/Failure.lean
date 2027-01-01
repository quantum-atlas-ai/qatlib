/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Budget
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Pulses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict positivity of the test does not rescue the existence implication
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- A counterexample even if a strictly positive higher-order
measurement and a strictly positive numerical series are required.
The requested length is precisely the length in (3) and (4). -/
theorem strict_failure :
    let p : ℕ := 1
    let r : ℕ := 1
    let N := 2*terms.length*5^(p-1)
    let t := Real.pi/2
    let ε : ℝ := 1/20
    let b := maximum terms (waves 0) mixed t
    ‖mixed‖ = 1 ∧ (waves 0).gen = (terms.map Flow.gen).sum ∧
    0 < p ∧ 0 < r ∧ N = 4 ∧ 0 < t ∧ 0 < ε ∧
    0 < b (2*p) ∧ Converges (2*p) N r t b ∧
    0 < budget (2*p) N r t b ∧ budget (2*p) N r t b ≤ ε ∧
    (∃ U, Generated (waves 0).gen U) ∧
    ∀ U, Generated (waves 0).gen U →
      ¬ ∃ (w : List (Gate (Completion Packet))) (c : ℂ),
        w.length = r*N ∧ (∀ G ∈ w, admissible G) ∧ ‖c‖ = 1 ∧
          ‖c • U t (mixed : Completion Packet) - product w (mixed : Completion Packet)‖ ≤ ε := by
  have hb := test_passes
  refine ⟨mixed_norm,exact_sum,by decide,by decide,rfl,by positivity,by norm_num,
    hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,⟨_,(waves 0).generated⟩,?_⟩
  rintro U hU ⟨w,c,hw,ha,hc,he⟩
  exact (show (1:ℝ)/20 < 73/1000 by norm_num).not_ge
    ((separated w ha (show w.length ≤ 4 from hw.le) hU c hc).trans he)

/-- In particular, the source second-order single block misses
the actual error tolerance. -/
theorem block_fails :
    ¬ Simulates terms (waves 0) mixed 0 1 (Real.pi/2) (1/20) := by
  intro h
  let w := execution terms 0 1 (Real.pi/2)
  have hw : w.length = 4 := by unfold w; rw [execution_length]; rfl
  have ha : ∀ G ∈ w, admissible G := by
    intro G hG
    obtain ⟨f,hf,a,_,U,hU,_⟩ := execution_times terms 0 1 (Real.pi/2) G hG
    exact ⟨f,hf,U,hU.1,_,hU.2.2⟩
  have he := separated w ha hw.le (waves 0).generated 1 norm_one
  rw [one_smul] at he
  exact (show (1:ℝ)/20 < 73/1000 by norm_num).not_ge
    (he.trans (h.physical (waves 0).generated))

/-- No finite real skew Lie family can contain these two active
operators. Otherwise the positive finite Lie theorem would apply. -/
theorem excludes_finite {J : Type} [Fintype J] [Nonempty J] (H : J → Operator Packet)
    (γ : J → J → J → ℝ) : ¬ Invariant terms (waves 0) H γ := by
  intro h
  apply block_fails
  exact h.criterion (by simp [terms]) mixed 0 (show (0:ℝ) ≤ Real.pi/2 by positivity)
    (by decide) test_passes.2.2.2

/-- The displaced control condition in the sufficient theorem
still fails even though the numerical majorant is strictly positive. -/
theorem excludes_control {V : Submodule ℝ (Operator Packet)} (h : Exact terms V (waves 0)) :
    ¬ Controlled terms 4 (Real.pi/2) := by
  intro hc
  apply block_fails
  exact h.criterion (by simp [terms]) mixed 0 (show (0:ℝ) ≤ Real.pi/2 by positivity)
    (by decide) (by
      simpa only [Nat.cast_one,div_one,terms,List.length_cons,List.length_nil,pow_zero,mul_one]
        using! hc) test_passes.2.1 test_passes.2.2.2

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
