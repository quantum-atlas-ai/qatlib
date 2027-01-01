/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Weights
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.DegreeProgram

@[expose] public section

/-!
# Agreement with the SK iteration for fixed angles

We prove uniqueness of the triangular solution, not only that one
candidate obeys its recurrence. The identification of the ensemble
limit with the formula of reference [13] is a separate input to the
last corollary, as in Eqs. (6.2) and (6.31).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


variable (β γ : Fin p → ℝ) {V : Edges p → ℂ}

private theorem reps_unique (hV : solves β γ V) (t : ℕ) {u : Edges p}
    (hu : u ∈ representatives p) (hl : level u ≤ t) : V u = W β γ u := by
  induction t generalizing u with
  | zero => exact False.elim (((represents _).mp hu).1 (Nat.eq_zero_of_le_zero hl))
  | succ t ih =>
    rw [hV.2.1 u hu,(W_solves β γ).2.1 u hu]
    exact row_congr β γ fun v hv h => ih hv (by omega)

theorem unique (hV : solves β γ V) : V = W β γ := by
  funext u
  by_cases h : level u = 0
  · rw [hV.1 u h,(W_solves β γ).1 u h]
  by_cases hr : u ∈ representatives p
  · exact reps_unique β γ hV p hr (depth_bound _)
  have he := reps_unique β γ hV p ((exactly_one h).mpr hr) (depth_bound _)
  rw [hV.2.2 u h,(W_solves β γ).2.2 u h] at he
  exact neg_injective he

theorem existsUnique : ∃! V, solves β γ V :=
  ⟨W β γ,W_solves β γ,fun _ h => unique β γ h⟩

/-- The value of the SK iteration from Section 4 of [13]. -/
def value := observable γ (W β γ)

/-- Eq. (6.31), with no optimization or restriction on the angle vectors. -/
theorem agreement : value β γ = nuPInf β γ := by
  rw [value,edge_readout,show W β γ = R β γ p from funext (W_eq β γ)]

theorem any_solution (hV : solves β γ V) : observable γ V = nuPInf β γ := by
  rw [unique β γ hV]
  exact agreement β γ

/-- The implemented finite-degree program converges to the SK recursion. -/
theorem degree_value :
    Filter.Tendsto (fun D => (Loops.degreeProgram β γ D).1)
      Filter.atTop (nhds (value β γ)) := by
  simp only [Loops.degreeProgram_spec,agreement]
  exact degree_limit β γ

/-- Use the external ensemble-limit representation in exactly one place. -/
theorem ensemble {average : ℕ → ℂ} (hV : solves β γ V)
    (h : Filter.Tendsto average Filter.atTop (nhds (observable γ V))) :
    Filter.Tendsto average Filter.atTop (nhds (nuPInf β γ)) := by
  rw [any_solution β γ hV] at h
  exact h

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
