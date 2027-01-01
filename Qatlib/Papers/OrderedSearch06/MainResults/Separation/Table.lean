/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.DualThree.Infeasible
public import Qatlib.Papers.OrderedSearch06.MainResults.DualFour.Infeasible
public import Qatlib.Papers.OrderedSearch06.MainResults.Three.Feasible
public import Qatlib.Papers.OrderedSearch06.MainResults.Four.Feasible
public import Qatlib.Papers.OrderedSearch06.MainResults.K2Row

@[expose] public section

/-!
# The three adjacent feasible and infeasible boundaries of Table I
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation


open Qatlib.Papers.OrderedSearch06.SdpForm

/-- At two, three and four queries, the tabulated size is feasible
and its immediate successor is infeasible in the printed SDP.
The five-query row in the source gives only a lower bound. -/
theorem table (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    PaperSDP (tableBaseN k) k ∧ ¬ PaperSDP (tableBaseN k + 1) k := by
  rcases hk with rfl | rfl | rfl
  · exact ⟨Three.six,not_paperSDP_seven_two⟩
  · exact ⟨Three.feasible,three_infeasible⟩
  · exact ⟨Four.feasible,four_infeasible⟩

/-- The same three adjacent boundaries, in terms of exact query words
commuting with translation on the doubled register. -/
theorem invariant_table {n k : ℕ} [NeZero n]
    (hk : k = 2 ∨ k = 3 ∨ k = 4) (hn : tableBaseN k = n) :
    PaperInvariantAlgorithm n k ∧ ¬ PaperInvariantAlgorithm (n+1) k := by
  obtain ⟨h₁,h₂⟩ := table k hk
  rw [hn] at h₁ h₂
  exact ⟨(invariant_algorithm_iff_paper_sdp n k).mpr h₁,
    fun h => h₂ ((invariant_algorithm_iff_paper_sdp (n+1) k).mp h)⟩

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
