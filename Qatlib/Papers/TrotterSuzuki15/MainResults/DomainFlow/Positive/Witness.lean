/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Basis
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Strong
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A countably infinite counterexample over a full interval of positive tolerances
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

/-- A concrete upper bound below one percent for the positive
series. This uses the same time and word count as the separation. -/
theorem under_one_percent :
    budget 2 4 1 (Real.pi/2) (maximum terms (waves 0) mixed (Real.pi/2)) ≤ 1/125 := by
  have ht : 0 ≤ Real.pi/2 := by positivity
  rw [(series_value ht).2]
  have hm := pow_le_pow_left₀ ht (show Real.pi/2 ≤ 11/7 by linarith [Real.pi_lt_d4]) 3
  unfold scale
  linarith

/-- The strict counterexample in one statement. The active terms
are the first two directions of a countably infinite real Lie basis.
The trajectory maxima are attained, the test has a strictly positive
term and the requested tolerance ranges over a nonempty interval.
Even a free global output phase cannot attain the tolerance. -/
theorem counterexample {ε : ℝ} (hε : 1/125 ≤ ε) (hε' : ε < 73/1000) :
    let p : ℕ := 1
    let r : ℕ := 1
    let N := 2*terms.length*5^(p-1)
    let t := Real.pi/2
    let b := maximum terms (waves 0) mixed t
    indices.Infinite ∧ LinearIndependent ℝ basisOp ∧
    Submodule.span ℝ (Set.range basisOp) = span ∧
    basisOp ⟨0,first_two.1⟩ = drift.gen ∧ basisOp ⟨1,first_two.2⟩ = reversePulse.gen ∧
    (∀ i, Skew (basisOp i)) ∧ (∀ i, ∃ U, Generated (basisOp i) U) ∧
    (∀ i j, ∃ c : indices →₀ ℝ, ad (basisOp i) (basisOp j) =
      c.sum (fun k a => a • basisOp k)) ∧
    Exact terms span (waves 0) ∧ (waves 0).gen = (terms.map Flow.gen).sum ∧
    0 < p ∧ 0 < r ∧ N = 4 ∧ 0 < t ∧ 0 < ε ∧ ‖mixed‖ = 1 ∧
    (∀ j, b j ∈ values terms (waves 0) mixed t j) ∧
    0 < b (2*p) ∧ Converges (2*p) N r t b ∧
    0 < budget (2*p) N r t b ∧ budget (2*p) N r t b ≤ ε ∧
    (∃ U, Generated (waves 0).gen U) ∧
    ∀ U, Generated (waves 0).gen U →
      ¬ ∃ (w : List (Gate (Completion Packet))) (c : ℂ),
        w.length ≤ r*N ∧ (∀ G ∈ w, admissible G) ∧ ‖c‖ = 1 ∧
          ‖c • U t (mixed : Completion Packet) - product w (mixed : Completion Packet)‖ ≤ ε := by
  obtain ⟨hi,hl,hs,h₀,h₁,hsk,hU,hr⟩ := actual_basis
  have hb := test_passes
  have ht : 0 < Real.pi/2 := by positivity
  refine ⟨hi,hl,hs,h₀,h₁,hsk,hU,hr,regular,exact_sum,by decide,by decide,rfl,ht,
    (show (0:ℝ) < 1/125 by norm_num).trans_le hε,mixed_norm,
    regular.attained (by simp [terms]) mixed ht.le,hb.1,hb.2.1,hb.2.2.1,
    under_one_percent.trans hε,⟨_,(waves 0).generated⟩,?_⟩
  rintro U hu ⟨w,c,hw,ha,hc,he⟩
  exact hε'.not_ge ((separated w ha hw hu c hc).trans he)

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
