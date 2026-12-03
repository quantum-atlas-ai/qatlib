/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ManyBodyLearn21.GroundLearning.MatrixTailScope
public import Qatlib.Papers.ManyBodyLearn21.GroundLearning.SimultaneousBound
import Mathlib.Tactic.NormNum

/-! A signed matrix draw and a perfectly correlated pair of site events. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.ManyBodyTailScope

open Qatlib.Papers.ManyBodyLearn21.GroundLearning
open scoped Matrix.Norms.L2Operator Classical

/-- The displayed unit-threshold tail is strictly below the actual finite failure mass. -/
theorem single_draw_bound_fails :
    printedShearBound <
      ∑ b ∈ Finset.univ.filter (fun b : Bool => 1 ≤ ‖signedShear b‖), shearSignLaw.prob b :=
  nonhermitian_source_tail_fails.2.2.2.2.trans_eq
    nonhermitian_source_tail_fails.2.2.2.1.symm

/-- On either nonempty subsystem, the same Boolean outcome records a miss. -/
def sharedMiss (s : Finset (Fin 2)) (b : Bool) : ℝ :=
  if s.Nonempty ∧ b = true then 1 else 0

/-- Both one-site failure events may coincide on the same outcome. Their individual
fair probabilities and the exact zero error of the empty set meet the union-bound hypotheses. -/
theorem shared_site_failure_le_one :
    (∑ b ∈ Finset.univ.filter (fun b => ∃ s : Finset (Fin 2), s.card ≤ 1 ∧ 1 ≤ sharedMiss s b),
      shearSignLaw.prob b) ≤ 1 := by
  have each (s : Finset (Fin 2)) (hs : s ∈ nonemptySiteSets 2 1) :
      (∑ b ∈ Finset.univ.filter (fun b => 1 ≤ sharedMiss s b), shearSignLaw.prob b) ≤ 1/2 := by
    have hne := (Finset.mem_filter.mp hs).2.1
    have hfilter : Finset.univ.filter (fun b => 1 ≤ sharedMiss s b) = {true} := by
      ext b
      cases b <;> norm_num [sharedMiss, hne]
    rw [hfilter]
    norm_num [shearSignLaw]
  have h := site_family_failure_le shearSignLaw 2 1 sharedMiss 1 (1/2)
    (by norm_num) (by norm_num) (by intro b; simp [sharedMiss]) each
  exact h.trans (by norm_num)

end QatlibTests.ManyBodyTailScope
