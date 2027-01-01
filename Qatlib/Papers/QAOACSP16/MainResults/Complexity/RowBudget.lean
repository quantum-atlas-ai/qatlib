/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.Search

@[expose] public section

/-!
# Counts for the complete search over the enumerated supports

Count a register preparation and one measurement per shot.
The gate total sums the actual executed lists over the distinct
shots. A measured register can be reset before the next shot.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Rows

open Readout Trial PredicateFour.CSPFamily
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} {k D r : ℕ} (hn : ∀ i, (F.scope i).Nonempty)
variable (ω : Fin F.m → P) (β γ : ℝ)

/-- The actual list executed on a given run of a specified row. -/
def task (t : Fin (2^k)) (_ : Fin r) := Gates.program (row F hn t).drive ω β γ

/-- Gate count summed over the independent preparations. -/
def gateTotal (k r : ℕ) :=
  ∑ t : Fin (2^k), ∑ i : Fin r, GateCount (task hn ω β γ t i)

/-- Only the input register is measured, once per run. -/
theorem measurements (k r : ℕ) :
    (∑ _t : Fin (2^k), ∑ _i : Fin r, (1:ℕ)) = 2^k*r := by simp

/-- Search over all rows multiplies the per-shot count by at most
2ᵏr. There is no additional degree factor from the support search. -/
theorem gate_bound (hw : F.BoundedArity k) :
    gateTotal hn ω β γ k r ≤ 2^k*r*(2*Fintype.card V + F.m*(2*k-1)) := by
  have h (t : Fin (2^k)) (i : Fin r) :
      GateCount (task hn ω β γ t i) ≤ 2*Fintype.card V + F.m*(2*k-1) := by
    let T := row F hn t
    exact (Gates.resources T.drive ω β γ
      (fun j => (Finset.card_le_card (T.inside j)).trans (hw j))).2.2.1
  exact (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => h t i).trans_eq (by simp [Nat.mul_assoc])

/-- The repetition count required by the guarantee with a positive
unnormalized second-moment floor v. -/
theorem run_bound (hw : F.BoundedArity k) (D : ℕ) (v s : ℝ) :
    let u := v/(2:ℝ)^k
    let d := Uniform.padded k D u
    gateTotal hn ω (Estimate.angle k) (Estimate.phaseAngle d) k (rounds k d u s) ≤
      2^k * (⌈Real.sqrt D * Real.log s / Uniform.coefficient k u⌉₊ + 1) *
        (2*Fintype.card V + F.m*(2*k-1)) := by
  intro u d
  rw [← Uniform.budget]
  exact gate_bound hn ω _ _ hw

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Rows
