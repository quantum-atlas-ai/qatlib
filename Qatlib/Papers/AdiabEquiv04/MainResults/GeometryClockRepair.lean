/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.FinCases
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockBoundary
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockPenalty

@[expose] public section

/-!
# The geometrical clock penalty with its three corner projectors

The three single-site projectors supplement the printed nearest-
neighbor projector sum in [AharonovEtAl2007Adiabatic], arXiv v2,
§4.4.1. The corrected penalty is zero on legal shapes and costs
at least one on the complementary shape basis.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The local projections either test a printed pair or one of three extra corners. -/
abbrev ClockConstraint (n R : ℕ) := (Site n R × Site n R) ⊕ Fin 3

/-- A corner projection detects its one forbidden phase. -/
def RejectsCorner {n R : ℕ} (hn : 0 < n) (corner : Fin 3) (shape : Shape n R) : Prop :=
  match corner.val with
  | 0 => shape (⟨0, hn⟩, 0) = .unborn
  | 1 => shape (⟨n - 1, by omega⟩, Fin.last R) = .dead
  | _ => shape (⟨0, hn⟩, Fin.last R) = .second

/-- A physical shape violates this printed or additional constraint. -/
def RejectsConstraint {n R : ℕ} (hn : 0 < n) (rule : ClockConstraint n R) (shape : Shape n R) : Prop :=
  match rule with
  | .inl pair => ViolatesTable pair.1 pair.2 shape
  | .inr corner => RejectsCorner hn corner shape

/-- A shape is legal exactly when every corrected constraint accepts it. -/
theorem legal_iff_no_constraint {n R : ℕ} (hn : 0 < n) (shape : Shape n R) :
    LegalShape shape ↔ ∀ rule : ClockConstraint n R, ¬ RejectsConstraint hn rule shape := by
  rw [legal_iff_table_and_corners hn]
  constructor
  · rintro ⟨ht, hb⟩ (pair | corner)
    · exact avoids_no_violation ht pair.1 pair.2
    · fin_cases corner
      · exact hb.1
      · exact hb.2.1
      · exact hb.2.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h (.inr 0), h (.inr 1), h (.inr 2)⟩
    · intro p q hadj
      cases ht : horizontalForbidden (shape p) (shape q) with
      | false => rfl
      | true => exact (h (.inl (p, q)) (Or.inl ⟨hadj, ht⟩)).elim
    · intro p q hadj
      cases ht : verticalForbidden (shape p) (shape q) with
      | false => rfl
      | true => exact (h (.inl (p, q)) (Or.inr ⟨hadj, ht⟩)).elim

/-- The corrected clock Hamiltonian is the sum of the diagonal test projectors. -/
def repairedClockHamiltonian {n R : ℕ} (hn : 0 < n) : Hamiltonian (Basis n R) := by
  classical
  let term (r : ClockConstraint n R) :=
    basisProj (fun w => RejectsConstraint hn r (shapeOf w))
  exact ⟨∑ r, term r, matSum_isHermitian term (fun r => basisProj_isHermitian _)⟩

/-- The additional projector acting on the corresponding corner site. -/
def cornerPenalty {n R : ℕ} (hn : 0 < n) (corner : Fin 3) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact basisProj (fun word => RejectsCorner hn corner (shapeOf word))

/-- The correction adds exactly three single-site projectors to the printed operator. -/
theorem repaired_clock_add_corners {n R : ℕ} (hn : 0 < n) :
    (repairedClockHamiltonian (R := R) hn).mat =
      (printedClockHamiltonian n R).mat + ∑ corner : Fin 3, cornerPenalty hn corner := by
  classical
  change (∑ r : ClockConstraint n R, basisProj (fun w => RejectsConstraint hn r (shapeOf w))) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- The diagonal coefficient is the number of rejected constraints. -/
def repairedClockWeight {n R : ℕ} (hn : 0 < n) (word : Basis n R) : ℝ := by
  classical
  exact ∑ rule : ClockConstraint n R, if RejectsConstraint hn rule (shapeOf word) then 1 else 0

/-- On the physical basis the Rayleigh expression weights each word by its rejection count. -/
theorem repaired_clock_rayleigh {n R : ℕ} (hn : 0 < n) (v : Vector (Basis n R)) :
    rayleigh (repairedClockHamiltonian hn).mat v =
      ∑ w, repairedClockWeight hn w * Complex.normSq (v w) := by
  classical
  change rayleigh (∑ rule : ClockConstraint n R, basisProj (fun w => RejectsConstraint hn rule (shapeOf w))) v = _
  rw [rayleigh_finset_sum]
  simp only [rayleigh_basisProj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [repairedClockWeight, Finset.sum_mul, ite_mul, one_mul, zero_mul]

/-- A legal word receives no corrected clock penalty. -/
theorem repaired_weight_legal {n R : ℕ} (hn : 0 < n) (word : Basis n R)
    (hw : LegalShape (shapeOf word)) : repairedClockWeight hn word = 0 := by
  classical
  have hj := (legal_iff_no_constraint hn (shapeOf word)).mp hw
  simp [repairedClockWeight, hj]

/-- An illegal word has corrected clock penalty at least one. -/
theorem repaired_weight_illegal {n R : ℕ} (hn : 0 < n) (word : Basis n R)
    (hw : ¬ LegalShape (shapeOf word)) : 1 ≤ repairedClockWeight hn word := by
  classical
  have hwitness : ∃ rule : ClockConstraint n R, RejectsConstraint hn rule (shapeOf word) := by
    by_contra hnone
    apply hw
    apply (legal_iff_no_constraint hn (shapeOf word)).mpr
    intro rule hrejected
    exact hnone ⟨rule, hrejected⟩
  obtain ⟨rule, h⟩ := hwitness
  unfold repairedClockWeight
  let cost (r : ClockConstraint n R) : ℝ := if RejectsConstraint hn r (shapeOf word) then 1 else 0
  have hle : cost rule ≤ ∑ r : ClockConstraint n R, cost r :=
    Finset.single_le_sum (fun r _ => by
      change 0 ≤ if RejectsConstraint hn r (shapeOf word) then (1 : ℝ) else 0
      split
      · exact zero_le_one
      · exact le_rfl) (Finset.mem_univ rule)
  simpa only [cost, ite_eq_left h] using hle

/-- The amended clock penalty gives the unit Rayleigh bound on the legal orthogonal complement. -/
theorem repaired_clock_complement_bound {n R : ℕ} (hn : 0 < n) (v : Vector (Basis n R))
    (hv : ∀ w, LegalShape (shapeOf w) → v w = 0) :
    normSq v ≤ rayleigh (repairedClockHamiltonian hn).mat v := by
  rw [repaired_clock_rayleigh, normSq]
  apply Finset.sum_le_sum
  intro word _
  by_cases hw : LegalShape (shapeOf word)
  · rw [hv word hw, Complex.normSq_zero, mul_zero]
  · exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (repaired_weight_illegal hn word hw)

/-- The amended clock penalty has zero Rayleigh expression on the legal span. -/
theorem repaired_clock_zero_on_legal {n R : ℕ} (hn : 0 < n) (v : Vector (Basis n R))
    (hv : ∀ w, ¬ LegalShape (shapeOf w) → v w = 0) :
    rayleigh (repairedClockHamiltonian hn).mat v = 0 := by
  rw [repaired_clock_rayleigh]
  apply Finset.sum_eq_zero
  intro word _
  by_cases hw : LegalShape (shapeOf word)
  · rw [repaired_weight_legal hn word hw, zero_mul]
  · rw [hv word hw, Complex.normSq_zero, mul_zero]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
