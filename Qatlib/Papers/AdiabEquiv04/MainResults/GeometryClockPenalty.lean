/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.Pi
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.SpectralBasics
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockRules

@[expose] public section

/-!
# The printed two-site clock-projector sum on the physical basis

[AharonovEtAl2007Adiabatic], arXiv v2, §4.4.1, sums the projector onto
each forbidden pair over its prescribed lattice edges. The sum has
an illegal all-unborn ground vector as well as the legal ground vectors.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The particular edge sees a forbidden pair from its oriented part of Table 1. -/
def ViolatesTable {n R : ℕ} (p q : Site n R) (shape : Shape n R) : Prop :=
  (HorizontalNeighbor p q ∧ horizontalForbidden (shape p) (shape q) = true) ∨
  (VerticalNeighbor p q ∧ verticalForbidden (shape p) (shape q) = true)

/-- The predicate is false on every pair when the shape passes the table. -/
theorem avoids_no_violation {n R : ℕ} {shape : Shape n R} (h : AvoidsTable shape)
    (p q : Site n R) : ¬ ViolatesTable p q shape := by
  rintro (⟨hEdge, hRule⟩ | ⟨hEdge, hRule⟩)
  · rw [h.1 p q hEdge] at hRule
    cases hRule
  · rw [h.2 p q hEdge] at hRule
    cases hRule

/-- On one oriented edge the physical diagonal projector tests its two particle phases. -/
def printedEdgePenalty {n R : ℕ} (e : Site n R × Site n R) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact basisProj (fun word => ViolatesTable e.1 e.2 (shapeOf word))

/-- The edge term vanishes for every ordered pair other than the printed neighbor types. -/
theorem printed_edge_zero {n R : ℕ} (p q : Site n R)
    (hh : ¬ HorizontalNeighbor p q) (hv : ¬ VerticalNeighbor p q) :
    printedEdgePenalty (p, q) = 0 := by
  classical
  ext x y
  simp [printedEdgePenalty, basisProj, ViolatesTable, hh, hv]

/-- The sum of all the nearest-neighbor phase projectors in the printed clock term. -/
def printedClockHamiltonian (n R : ℕ) : Hamiltonian (Basis n R) := by
  classical
  refine ⟨∑ e : Site n R × Site n R, printedEdgePenalty e, ?_⟩
  change (∑ e : Site n R × Site n R, printedEdgePenalty e)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun e _ => (basisProj_isHermitian _).eq)

/-- Every term in the printed clock Hamiltonian has a nonnegative Rayleigh expression. -/
theorem printed_clock_nonneg (n R : ℕ) : IsPositive (printedClockHamiltonian n R).mat := by
  classical
  apply IsPositive.finset_sum
  intro e he
  exact basisProj_isPositive _

/-- A product basis vector passing all the printed tests has zero clock energy. -/
theorem printed_clock_kills {n R : ℕ} (word : Basis n R) (h : AvoidsTable (shapeOf word)) :
    (printedClockHamiltonian n R).mat *ᵥ basisKet word = 0 := by
  classical
  have hEdge (e : Site n R × Site n R) : printedEdgePenalty e *ᵥ basisKet word = 0 := by
    unfold printedEdgePenalty
    rw [basisProj_mulVec]
    funext x
    by_cases hx : x = word
    · subst x
      simp [avoids_no_violation h e.1 e.2]
    · simp [basisKet, hx]
  change (∑ e : Site n R × Site n R, printedEdgePenalty e) *ᵥ basisKet word = 0
  rw [Matrix.sum_mulVec]
  simp only [hEdge, Finset.sum_const_zero]

/-- The printed clock term has an illegal normalized ground vector on every nonempty row layout. -/
theorem printed_clock_illegal_ground {n R : ℕ} (hn : 0 < n) :
    let word : Basis n R := fun _ => .unborn
    ¬ LegalShape (shapeOf word) ∧ IsGroundVector (printedClockHamiltonian n R) (basisKet word) ∧
      (printedClockHamiltonian n R).mat *ᵥ basisKet word = 0 := by
  intro word
  have hShape : AvoidsTable (shapeOf word) ∧ ¬ LegalShape (shapeOf word) :=
    unborn_table_counterexample hn
  have hZero := printed_clock_kills word hShape.1
  refine ⟨hShape.2, ⟨isNormalized_basisKet word, ?_⟩, hZero⟩
  intro ψ _
  have hEnergy : rayleigh (printedClockHamiltonian n R).mat (basisKet word) = 0 := by
    simp [rayleigh, hZero]
  rw [hEnergy]
  exact printed_clock_nonneg n R ψ

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
