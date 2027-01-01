/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Cap

@[expose] public section

/-!
# The two-equation test for the unqualified page 9 probability
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Loose

open Physical GridBound

/-- Two positive parity constraints 012 and 013. There is no condition on
the last index except that the triple is in increasing order. -/
def two : E3Instance 4 where
  d p := if p.first = 0 ∧ p.second = 1 then 1 else 0
  dval p := by split <;> simp

/-- Exactly two constraints are active. -/
theorem size : two.numEquations = 2 := by
  decide +kernel

/-- This fixed instance obeys every positive upper bound on the excess
degree. A loose upper bound has no requirement to be attained. -/
theorem bounded {D : ℕ} (hD : 0 < D) : two.BoundedOccurrence D := by
  intro a
  have h : two.BoundedOccurrence 1 := by
    unfold E3Instance.BoundedOccurrence
    decide +kernel
  exact (h a).trans (Nat.add_le_add_right hD 1)

/-- Failing to beat the baseline means satisfying at most one equation. -/
def bad : Finset (Basis 4) := Finset.univ.filter (fun x => two.satisfiedCount x ≤ 1)

/-- Of sixteen assignments only four solve both equations. -/
theorem count_bad : bad.card = 12 := by
  decide +kernel

end Qatlib.Papers.QAOABddOcc14.MainResults.Loose
