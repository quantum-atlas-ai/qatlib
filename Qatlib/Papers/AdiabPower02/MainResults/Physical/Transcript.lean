/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Theorem2
public import Qatlib.Papers.AdiabPower02.MainResults.LowWeightCount
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonadaptive transcript for the three-variable cost oracle

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
variable {n : ℕ}

namespace Queries

/-- Low-weight oracle addresses, in a fixed order independent of all replies. -/
def schedule (n : ℕ) : List (Finset (Fin n)) :=
  (lowWeightAssignments n).toList

/-- One call for the head address followed by the calls for the remaining list.
The stored pairs retain the addresses actually queried. -/
def ask (F : Finset (Fin n) → ℤ) (qs : List (Finset (Fin n))) :
    List (Finset (Fin n) × ℤ) :=
  qs.map fun I => (I, F I)

/-- Search a stored transcript. The zero default applies only to missing entries. -/
def entry (t : List (Finset (Fin n) × ℤ)) (I : Finset (Fin n)) : ℤ :=
  match t with
  | [] => 0
  | (J, v) :: tail => if I = J then v else entry tail I

/-- Projecting a transcript onto its addresses recovers the complete call sequence. -/
theorem addresses (F : Finset (Fin n) → ℤ) (qs : List (Finset (Fin n))) :
    (ask F qs).map Prod.fst = qs := by
  simp [ask, Function.comp_def]

/-- Reading a queried address from the stored data reproduces its reply. -/
theorem entry_ask (F : Finset (Fin n) → ℤ) {I : Finset (Fin n)}
    {qs : List (Finset (Fin n))} (h : I ∈ qs) :
    entry (ask F qs) I = F I := by
  induction qs with
  | nil => simp at h
  | cons J qs ih =>
    change (if I = J then F J else entry (ask F qs) I) = F I
    by_cases e : I = J
    · rw [ite_eq_left e, e]
    rw [ite_eq_right e]
    exact ih ((List.mem_cons.mp h).resolve_left e)

/-- Each address of weight at most three appears once. Larger weights are never queried. -/
theorem once (F : Finset (Fin n) → ℤ) (I : Finset (Fin n)) :
    ((ask F (schedule n)).map Prod.fst).count I = if I.card ≤ 3 then 1 else 0 := by
  rw [addresses]
  have h : I ∈ schedule n ↔ I.card ≤ 3 := by simp [schedule, lowWeightAssignments]
  split
  · exact List.count_eq_one_of_mem (Finset.nodup_toList _) (h.mpr ‹_›)
  · exact List.count_eq_zero_of_not_mem (mt h.mp ‹_›)

/-- Exact query count including the empty assignment and all boundary cases n < 3. -/
theorem calls (F : Finset (Fin n) → ℤ) :
    (ask F (schedule n)).length = 1 + n + n.choose 2 + n.choose 3 := by
  rw [ask, List.length_map, schedule, Finset.length_toList, card_lowWeightAssignments]

/-- An explicit cubic upper bound including multiplicities in a formula. -/
theorem cubic (hn : 1 ≤ n) (F : Finset (Fin n) → ℤ) :
    (ask F (schedule n)).length ≤ 4 * n ^ 3 := by
  rw [calls]
  have h₁ := Nat.choose_le_pow n 2
  have h₂ := Nat.choose_le_pow n 3
  have h₃ : n ≤ n^2 := by nlinarith
  have h₄ : n^2 ≤ n^3 := by nlinarith [Nat.mul_le_mul_left (n^2) hn]
  omega

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
