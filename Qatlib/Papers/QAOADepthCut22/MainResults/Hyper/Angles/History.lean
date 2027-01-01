/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Determinant
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Readout

@[expose] public section

/-!
# Using one checked triangular transcript for two response rows

The last two columns of a single replay suffice. Extend the old
column by a final unit entry before forming the mixed scalar.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Message Ternary

namespace Terminal

/-- All matrix columns have been replayed with the given exact input. -/
def Replayed {p : ℕ} (T : Table) (β γ : Fin p → ℝ) :=
  T.Angles (Input.physical β γ) p ∧
    ∀ t < p, T.Valid t ∧ T.Replays t (T.root t)

/-- Append the exact diagonal entry of the moment matrix. -/
def previous (T : Table) (p i : ℕ) : Ball × Ball :=
  if i = p then (1,0) else T.value p i

namespace Replayed

variable {p : ℕ} {T : Table} {β γ : Fin (p+1) → ℝ} (h : Replayed T β γ)
include h

/-- The certified replay provides the terminal cosine without another input. -/
theorem cosine : (T.drive.c p).Holds (Real.cos (2 * β (Fin.last p))) := by
  have hp := Nat.lt_succ_self p
  have he := ((h.2 p hp).1.rotation ((h.1 p hp).1)).1
  simpa only [Fin.last,Input.drive,Input.physical,dite_eq_left hp] using he

/-- The previous column encloses the row with zero final mixer. -/
theorem zero (i : Fin (p+1)) :
    Table.Encloses (previous T p i) (row (append (Fin.init β) 0) γ i) := by
  rw [last_column,previous]
  by_cases hi : i.val = p
  · rw [ite_eq_left hi,ite_eq_left hi]
    exact ⟨Ball.holds_one,Ball.holds_zero⟩
  rw [ite_eq_right hi,ite_eq_right hi]
  have hl : i.val < p := by omega
  have aux (t : ℕ) (ht : t ≤ p) : T.Certified (Input.physical β γ) t := by
    induction t with
    | zero => exact Table.start _ _
    | succ t ih =>
      have hp : t < p+1 := by omega
      exact (ih (by omega)).advance (h.2 t hp).1
        (fun r hr => h.1 r (by omega)) (fun j hj => Input.physical_column β γ j t hj hp)
        (h.2 t hp).2
  have e := (aux p le_rfl).2.2 i hl
  rw [← Input.physical_column β γ i p hl (Nat.lt_succ_self _)] at e
  simpa only [Fin.last,Input.physical,dite_eq_left (And.intro i.isLt (Nat.lt_succ_self p))] using e

/-- The final column encloses the actual row. -/
theorem supplied (i : Fin (p+1)) :
    Table.Encloses (T.value (p+1) i) (row β γ i) :=
  Table.enclose β γ h.1 h.2 i

end Replayed

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
