/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Layer
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact depth of the original QAOA schedule

The upper bound mp + p on page 3 of arXiv:1411.4028v1 counts
layers acting on the supplied product state in Eq. (5). No
preparation or measurement gate is included in that number.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Qatlib.Foundations.QueryWordCore.Circuit
open Schedule

namespace Clauses

variable (C : Clauses V I) [DecidableEq I]

/-- The physical time slots, with cost before mixer in every round. -/
def program : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → List (List (Operation V))
  | 0, _, _ => []
  | p+1, β, γ => (C.serial (γ 0) Finset.univ.toList ++ mixing V (β 0)) ++
      program p (fun i => β i.succ) (fun i => γ i.succ)

/-- For clauses of width at most k, an explicit mp+p depth schedule
executes the full alternating unitary with p(m+n) exact gates.
A one-wire mixer is still available for constant predicates. -/
theorem program_runs {k : ℕ} (hk : ∀ i, (C.wires i).card ≤ k) (β γ : Fin p → ℝ) :
    Runs (max 1 k) (C.program p β γ) (circuit p β γ C.cost)
      (Fintype.card I * p + p) (p * (Fintype.card I + Fintype.card V)) := by
  induction p with
  | zero => simpa [program,circuit] using! Runs.empty (V := V) (max 1 k)
  | succ p ih =>
    rw [program,circuit,step]
    have hc := C.cost_runs (γ 0) (fun i => (hk i).trans (le_max_right 1 k))
    have hm := mixing_runs (V := V) (le_max_left 1 k) (β 0)
    rw [show Fintype.card I * (p+1) + (p+1) =
      (Fintype.card I + 1) + (Fintype.card I * p + p) by ring,
      Nat.succ_mul, Nat.add_comm (p * _)]
    exact (hc.append hm).append (ih _ _)

/-- The same scheduled gates run on the uniform product state, use no
oracle queries and reproduce each measured Born probability. -/
theorem program_output (β γ : Fin p → ℝ) :
    let W := word (C.program p β γ)
    IsUnitaryCircuit W ∧ QueryCount W = 0 ∧
      Run 1 W (plus V) = state β γ C.cost ∧
      ∀ x, ‖Run 1 W (plus V) x‖^2 = probability β γ C.cost x := by
  have h := C.program_runs (k := Fintype.card V) (fun i => Finset.card_le_univ _) β γ
  exact ⟨h.physical.1,h.physical.2,h.run _,fun _ => by rw [h.run]; rfl⟩

end Clauses

end Qatlib.Papers.QAOAOrig14.MainResults
