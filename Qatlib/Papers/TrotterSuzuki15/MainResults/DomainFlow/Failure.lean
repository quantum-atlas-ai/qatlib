/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unrestricted existential conclusion fails at a convergent zero budget
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



open UniformSpace (Completion)

/-- The actual series in (4) converges and equals zero for every
positive order and every finite time in this example. -/
theorem budget_zero (p N r : ℕ) (hp : 0 < p) (t : ℝ) :
    Converges (2*p) N r t (maximum pair total input t) ∧
      budget (2*p) N r t (maximum pair total input t) = 0 := by
  have h (i : ℕ) := profile_zero t (show 0 < 2*p+i by omega)
  simp only [Converges,budget,h,mul_zero,summable_zero,tsum_zero,and_self]

/-- At order two and one block, the literal input, precision,
convergence and cost hypotheses hold but no four-factor product
of the allowed physical exponentials attains the requested error. -/
theorem existence_fails :
    let p : ℕ := 1
    let r : ℕ := 1
    let N := 2*pair.length*5^(p-1)
    let t := Real.pi/2
    let ε : ℝ := 1/2
    ‖input‖ = 1 ∧ total.gen = (pair.map Flow.gen).sum ∧
    0 < ε ∧ 0 < t ∧ 0 < p ∧ 0 < r ∧ N = 4 ∧
    Converges (2*p) N r t (maximum pair total input t) ∧
    budget (2*p) N r t (maximum pair total input t) ≤ ε ∧
    (∃ U, Generated total.gen U) ∧
    ∀ U, Generated total.gen U →
      ¬ ∃ w : List (Gate (Completion Packet)), w.length = r*N ∧
        (∀ G ∈ w, Allowed G) ∧
        ‖U t (input : Completion Packet) - product w (input : Completion Packet)‖ ≤ ε := by
  have hb := budget_zero 1 4 1 (by decide) (Real.pi/2)
  refine ⟨input_norm,pair_sum,by norm_num,by positivity,by decide,by decide,rfl,hb.1,
    hb.2.trans_le (by norm_num),⟨_,total.generated⟩,?_⟩
  rintro U hU ⟨w,hw,ha,he⟩
  change w.length = 4 at hw
  have hh := four_far w ha hw.le hU
  exact (show (1:ℝ)/2 < 21/25 by norm_num).not_ge (hh.trans he)

/-- No finite common Lie family can contain these two active
generators with real structure constants and skew pairing. This is
a consequence of the finite-algebra theorem and the obstruction,
and uses no assertion about analytic continuation. -/
theorem no_finite {J : Type} [Fintype J] [Nonempty J] (H : J → Operator Packet)
    (γ : J → J → J → ℝ) : ¬ Invariant pair total H γ := by
  intro h
  have hh := h.criterion (by simp [pair]) input 0 (r := 1) (ε := 0)
    (show (0:ℝ) ≤ Real.pi/2 by positivity) (by decide)
    (budget_zero 1 4 1 (by decide) (Real.pi/2)).2.le
  let w := execution pair 0 1 (Real.pi/2)
  have hw : w.length = 4 := by unfold w; rw [execution_length]; rfl
  have ha : ∀ G ∈ w, Allowed G := by
    intro G hG
    obtain ⟨f,hf,a,_,U,hU,_⟩ := execution_times pair 0 1 (Real.pi/2) G hG
    exact ⟨f,hf,U,hU.1,_,hU.2.2⟩
  have hx := four_far w ha hw.le total.generated
  exact (show (0:ℝ) < 21/25 by norm_num).not_ge (hx.trans (hh.physical total.generated))

/-- The auxiliary convergence control in the regular infinite
family theorem cannot follow from exact-orbit convergence and
regularity alone. -/
theorem displaced_requirement (V : Submodule ℝ (Operator Packet))
    (h : Exact pair V total) : ¬ Controlled pair 4 (Real.pi/2) := by
  intro hc
  have hb := budget_zero 1 4 1 (by decide) (Real.pi/2)
  have hh := h.criterion (by simp [pair]) input 0 (r := 1) (ε := 0)
    (show (0:ℝ) ≤ Real.pi/2 by positivity) (by decide) (by
      simpa only [Nat.cast_one,div_one,pair,List.length_cons,List.length_nil,pow_zero,mul_one]
        using! hc) hb.1 hb.2.le
  let w := execution pair 0 1 (Real.pi/2)
  have ha : ∀ G ∈ w, Allowed G := by
    intro G hG
    obtain ⟨f,hf,a,_,U,hU,_⟩ := execution_times pair 0 1 (Real.pi/2) G hG
    exact ⟨f,hf,U,hU.1,_,hU.2.2⟩
  have hw : w.length = 4 := by unfold w; rw [execution_length]; rfl
  have hx := four_far w ha hw.le total.generated
  exact (show (0:ℝ) < 21/25 by norm_num).not_ge (hx.trans (hh.physical total.generated))

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
