/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws

/-!
# Sorted planar points, data access, and supporting lines

The input and geometry used in [FukuzawaEtAl2025QuantumCombine],
Sections 2–4. A finite register encodes the points. The bridge certificate
uses two strict contacts on opposite sides of the vertical separator.
-/

@[expose] public section

namespace Qatlib.Concepts.PlanarOutput.PlanarAccess

/-- A planar point with real coordinates. -/
abbrev Point := ℝ × ℝ

/-- The Section 3 dominance relation is strict in both coordinates. -/
def Dominates (p q : Point) : Prop :=
  q.1 < p.1 ∧ q.2 < p.2

/-- The input order allows equal x-coordinates, with y breaking ties. -/
def LexSorted {n : Nat} (points : Fin n → Point) : Prop :=
  ∀ i j, i.val < j.val →
    (points i).1 < (points j).1 ∨
      ((points i).1 = (points j).1 ∧ (points i).2 ≤ (points j).2)

/-- An indexed unitary maps the zero data register to the encoded point,
preserving the address. The finite encoding and decoding are supplied. -/
structure IndexedPointOracle {n : Nat} (points : Fin n → Point)
    (Code : Type) [Fintype Code] [DecidableEq Code] where
  blank : Code
  label : Fin n → Code
  decode : Code → Point
  decoded : ∀ i, decode (label i) = points i
  unitary : Matrix.unitaryGroup (Fin n × Code) ℂ
  loads : ∀ i (row : Fin n × Code),
    unitary.val row (i, blank) = if row = (i, label i) then 1 else 0

/-- The tallest point of a right-hand block detects every possible
dominator from that block when the x-coordinates are strictly separated. -/
theorem right_dominator_iff_below_tallest {n : Nat} (points : Fin n → Point)
    (block : Finset (Fin n)) (query : Point) (tallest : Fin n)
    (member : tallest ∈ block) (separated : ∀ i ∈ block, query.1 < (points i).1)
    (highest : ∀ i ∈ block, (points i).2 ≤ (points tallest).2) :
    (∃ i ∈ block, Dominates (points i) query) ↔ query.2 < (points tallest).2 := by
  constructor
  · rintro ⟨i, present, _, above⟩
    exact above.trans_le (highest i present)
  · intro above
    exact ⟨tallest, member, separated tallest member, above⟩

/-- Moving the separator to x = 0 gives the dual line of a point. -/
noncomputable def dualHeight (separator : ℝ) (p : Point) (slope : ℝ) : ℝ :=
  (p.1 - separator) * slope - p.2

/-- A dual point lies in every lower halfplane. -/
def DualFeasible {n : Nat} (points : Fin n → Point) (separator slope height : ℝ) : Prop :=
  ∀ i, height ≤ dualHeight separator (points i) slope

/-- A feasible point with tight contacts to the left and right of the
separator is highest in the dual intersection. -/
theorem crossing_contacts_certify_dual_optimum {n : Nat} (points : Fin n → Point)
    {separator slope height : ℝ} (left right : Fin n)
    (leftOf : (points left).1 < separator) (rightOf : separator < (points right).1)
    (tightLeft : height = dualHeight separator (points left) slope)
    (tightRight : height = dualHeight separator (points right) slope)
    (feasible : DualFeasible points separator slope height) :
    DualFeasible points separator slope height ∧
      ∀ m y, DualFeasible points separator m y → y ≤ height := by
  refine ⟨feasible, ?_⟩
  intro m y other
  by_cases before : m ≤ slope
  · rw [tightRight]
    exact (other right).trans (sub_le_sub_right
      (mul_le_mul_of_nonneg_left before (sub_nonneg.mpr rightOf.le)) _)
  · rw [tightLeft]
    exact (other left).trans (sub_le_sub_right
      (mul_le_mul_of_nonpos_left (le_of_not_ge before) (sub_nonpos.mpr leftOf.le)) _)

end Qatlib.Concepts.PlanarOutput.PlanarAccess
