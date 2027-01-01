/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite bounded-generator specialization and comparison of L exponents
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


open SourceTermCount

/-- Cap the working error at the physical duration, so that the
source accuracy regime is automatic for positive t and ε. -/
def boundedSteps (p L : ℕ) (t ε : ℝ) :=
  sourceSegments p L 2 1 t (min ε t)

/-- A uniform constant for the author's upper bound in note [25].
It depends only on the two fixed parameters. -/
def boundedConstant (t ε : ℝ) := 20*t*(t/min ε t)+2

/-- The word built under the bounded-generator premise works
simultaneously for every input and has the claimed exponent of L.
The comparison to the earlier paper concerns just the two formulas. -/
theorem bounded_word (hs : List (Matrix I I ℂ)) (hL : 0 < hs.length)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) (hm : ∀ X ∈ hs, ‖X‖ ≤ 1)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (k : ℕ) :
    let r := boundedSteps (k+1) hs.length t ε
    let w := recursiveSuzukiWord hs k t r
    0 < r ∧ w.prod ∈ Matrix.unitaryGroup I ℂ ∧
    ‖NormedSpace.exp (t • hs.sum) - w.prod‖ ≤ ε ∧
    (w.length:ℝ) ≤ boundedConstant t ε * boundedScale (k+1) hs.length ∧
    ∀ v : Space I, ‖v‖ ≤ 1 → Simulates hs v k r t ε := by
  let r := boundedSteps (k+1) hs.length t ε
  have he : 0 < min ε t := lt_min hε ht
  have hyt : min ε t ≤ 1*t := by simp
  have hl : 1 ≤ (hs.length:ℝ) := by exact_mod_cast hL
  have hr : 0 < r := segments_pos _ hl (by norm_num) (by norm_num) ht.le he hyt
  have hv (v : Space I) (hn : ‖v‖ ≤ 1) : Simulates hs v k r t ε := by
    refine series_criterion hs v k hskew ht.le hr ?_
    exact (geometric_criterion k hL (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (0:ℝ) ≤ 1) ht he hyt hr (Nat.le_ceil _) (beta_nn hs v t)
      (bounded_profile hs v hskew hm hn t)).trans (min_le_left _ _)
  have hw := hv 0 (by simp)
  refine ⟨hr,hw.1,?_,?_,hv⟩
  · rw [Matrix.cstar_norm_def]
    exact ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
      (fun x hx => (hv x hx.le).2.2.2)
  rw [hw.2.1]
  have hc := bounded_cost (p := k+1) (by omega) hl ht he (min_le_right _ _)
  rw [sourceNumTerms,sourceMacroCount,Nat.add_sub_cancel] at hc
  push_cast
  exact hc

/-- At every fixed positive order the ratio between the author's
L dependence and the cited comparison in [5] tends to zero. -/
theorem comparison_limit {p : ℕ} (hp : 0 < p) :
    Tendsto (fun L : ℝ => L^(2+1/(p:ℝ)) / L^(3+1/(2*(p:ℝ)))) atTop (𝓝 0) := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have he : 0 < 1-1/(2*(p:ℝ)) := by
    rw [sub_pos,div_lt_one (by positivity)]
    linarith
  refine (tendsto_rpow_neg_atTop he).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [← Real.rpow_sub hL]
  congr 1
  field_simp
  ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
