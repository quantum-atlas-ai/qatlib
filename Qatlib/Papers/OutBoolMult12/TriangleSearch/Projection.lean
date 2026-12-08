/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Triangle witnesses for Boolean matrix multiplication

[LeGall2012], Section 2 and Proposition 4.1, pp. 1467 and 1469–1470, encode a
nonzero entry by a tripartite triangle and erase the row-column edge
after reporting it. The mask records eligible row-column edges. The
remaining true output count drops by one per accepted witness even
when an entry has many witnesses. The traversal bound charges one
terminal call per block and does not analyze quantum triangle finding.

* [Le Gall, 2012](https://doi.org/10.1137/1.9781611973099.116)
-/

namespace Qatlib.Papers.OutBoolMult12

variable {I J K : Type*}

/-- The Boolean product is nonzero at an entry exactly when it has an inner-index witness. -/
def ProductEntry (A : I → K → Bool) (B : K → J → Bool) (e : I × J) : Prop :=
  ∃ k, A e.1 k = true ∧ B k e.2 = true

instance [Fintype K] (A : I → K → Bool) (B : K → J → Bool) (e : I × J) :
    Decidable (ProductEntry A B e) :=
  inferInstanceAs (Decidable (∃ k, A e.1 k = true ∧ B k e.2 = true))

/-- The three tripartite edges needed for a currently eligible witness. -/
def TriangleAt (A : I → K → Bool) (B : K → J → Bool)
    (eligible : Finset (I × J)) (e : I × J) (k : K) : Prop :=
  e ∈ eligible ∧ A e.1 k = true ∧ B k e.2 = true

/-- Filter the live row-column edges to the entries with some witness. -/
def remaining [Fintype K] (A : I → K → Bool) (B : K → J → Bool)
    (eligible : Finset (I × J)) : Finset (I × J) :=
  eligible.filter (ProductEntry A B)

/-- The projected triangles are exactly the remaining nonzero output entries. -/
theorem mem_remaining_iff [Fintype K] (A : I → K → Bool) (B : K → J → Bool)
    (eligible : Finset (I × J)) (e : I × J) :
    e ∈ remaining A B eligible ↔ ∃ k, TriangleAt A B eligible e k := by
  rw [remaining, Finset.mem_filter]
  exact ⟨fun ⟨he, k, hk⟩ => ⟨k, he, hk⟩, fun ⟨k, he, hk⟩ => ⟨he, k, hk⟩⟩

variable [DecidableEq I] [DecidableEq J]

/-- Accept only genuine triangle witnesses and erase their coordinate from the live mask. -/
def reportWitness (A : I → K → Bool) (B : K → J → Bool)
    (eligible : Finset (I × J)) (e : I × J) (k : K) : Option (Finset (I × J)) :=
  if e ∈ eligible ∧ A e.1 k = true ∧ B k e.2 = true then some (eligible.erase e) else none

/-- A valid witness returns the erased mask, and an invalid one leaves no report. -/
theorem report_witness_eq_some_iff (A : I → K → Bool) (B : K → J → Bool)
    (eligible eligible' : Finset (I × J)) (e : I × J) (k : K) :
    reportWitness A B eligible e k = some eligible' ↔
      TriangleAt A B eligible e k ∧ eligible' = eligible.erase e := by
  by_cases h : e ∈ eligible ∧ A e.1 k = true ∧ B k e.2 = true
  · simp [reportWitness, TriangleAt, h, eq_comm]
  · simp [reportWitness, TriangleAt, h]

variable [Fintype K]

/-- Erasing a coordinate removes all witnesses of that coordinate from the projection. -/
theorem remaining_erase (A : I → K → Bool) (B : K → J → Bool)
    (eligible : Finset (I × J)) (e : I × J) :
    remaining A B (eligible.erase e) = (remaining A B eligible).erase e := by
  ext x
  simp [remaining, and_assoc]

/-- Each accepted witness consumes exactly one previously unreported nonzero entry. -/
theorem accepted_report_spends_one (A : I → K → Bool) (B : K → J → Bool)
    {eligible eligible' : Finset (I × J)} {e : I × J} {k : K}
    (h : reportWitness A B eligible e k = some eligible') :
    (remaining A B eligible').card + 1 = (remaining A B eligible).card := by
  obtain ⟨hw, rfl⟩ := (report_witness_eq_some_iff A B eligible eligible' e k).mp h
  rw [remaining_erase]
  exact Finset.card_erase_add_one ((mem_remaining_iff A B eligible e).mpr ⟨k, hw⟩)

/-- A report trace records the count of accepted triangle witnesses across blocks. -/
inductive ReportingTrace (A : I → K → Bool) (B : K → J → Bool) :
    Finset (I × J) → Finset (I × J) → ℕ → Prop where
  | empty (eligible) : ReportingTrace A B eligible eligible 0
  | step {initial current next count e k}
      (previous : ReportingTrace A B initial current count)
      (accepted : reportWitness A B current e k = some next) :
      ReportingTrace A B initial next (count + 1)

/-- The number of accepted calls plus the residual support equals the original support. -/
theorem trace_count (A : I → K → Bool) (B : K → J → Bool)
    {initial final : Finset (I × J)} {count : ℕ}
    (trace : ReportingTrace A B initial final count) :
    (remaining A B final).card + count = (remaining A B initial).card := by
  induction trace with
  | empty => simp
  | step _ accepted ih =>
    have h := accepted_report_spends_one A B accepted
    omega

/-- Charging at most one terminal call per block bounds the total by support plus blocks. -/
theorem calls_le_support_add_blocks (A : I → K → Bool) (B : K → J → Bool)
    {initial final : Finset (I × J)} {count terminal blocks : ℕ}
    (trace : ReportingTrace A B initial final count) (h : terminal ≤ blocks) :
    count + terminal ≤ (remaining A B initial).card + blocks := by
  have hcount := trace_count A B trace
  omega

/-- An empty true support admits only terminal calls, bounded by the number of inspected blocks. -/
theorem zero_output_calls_le_blocks (A : I → K → Bool) (B : K → J → Bool)
    {initial final : Finset (I × J)} {count terminal blocks : ℕ}
    (trace : ReportingTrace A B initial final count)
    (hzero : remaining A B initial = ∅) (hterminal : terminal ≤ blocks) :
    count = 0 ∧ count + terminal ≤ blocks := by
  have hcount := trace_count A B trace
  simp only [hzero, Finset.card_empty] at hcount
  have hz : count = 0 := by omega
  exact ⟨hz, by simpa [hz] using hterminal⟩

end Qatlib.Papers.OutBoolMult12
