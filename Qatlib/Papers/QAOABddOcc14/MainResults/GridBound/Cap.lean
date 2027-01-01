/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Worst
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# One budget for loose and tight degree bounds
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Real (log exp sqrt)

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist Physical

variable {n D d r : ℕ} {A : E3Instance n}

/-- No variable occurs more times than the number of present equations. -/
theorem cap (hb : A.BoundedOccurrence D) : A.BoundedOccurrence (min D A.numEquations) := by
  intro v
  rw [← min_add_add_right, le_min_iff]
  refine ⟨hb v,le_trans ?_ (Nat.le_succ A.numEquations)⟩
  apply Finset.card_le_card
  exact fun _ hp => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2.1⟩

/-- Widening a large degree bound can only reduce the advertised target. -/
theorem target_anti (hd : 0 < d) (hx : 0 < log d) (hle : d ≤ D) (m : ℕ) :
    target D m ≤ target d m := by
  rw [target_eq,target_eq]
  apply add_le_add_right
  unfold gain
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have he : (d:ℝ) ≤ D := by exact_mod_cast hle
  exact mul_le_mul (by gcongr) (Real.log_le_log (by positivity) he) hx.le (by positivity)

/-- A good row among the settings of the capped grid has enough slack
for the sample size on page 9, even if D happens to exceed m. -/
theorem good_row (hb : A.BoundedOccurrence D) (hd : 0 < d) (hx : 10^9 ≤ log d)
    (he : d = min D A.numEquations) :
    ∃ i : Fin (order d + 1), target D A.numEquations ≤
      (clauses A).mean (p := 1) (fun _ => Real.pi/4) (fun _ => angle d (order d) i) - 2 := by
  have hd' : d ≤ D := he.le.trans (min_le_left _ _)
  have hm : d ≤ A.numEquations := he.le.trans (min_le_right _ _)
  have hc := cap hb
  rw [← he] at hc
  obtain ⟨i,hi,h⟩ := equation44 hc hd hx
  refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,le_sub_iff_add_le.mpr ?_⟩
  exact (add_le_add (target_anti hd (by linarith only [hx]) hd' _)
    (two_le_slack hd hx hm)).trans h

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
