/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
# The printed nearest-neighbor tests for the geometrical clock

Table 1 of [AharonovEtAl2007Adiabatic], arXiv v2, §4.4.1, gives
ordered horizontal and vertical phase pairs for the nearest-neighbor
clock penalty. Each legal shape passes these tests. The printed tests
also accept uniform inactive shapes and allow a down stage to extend
past the final round, so the converse of Claim 4.2 needs boundary rules.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- A horizontal rule is evaluated from the left-hand site to its right-hand neighbor. -/
def HorizontalNeighbor {n R : ℕ} (p q : Site n R) : Prop :=
  p.1 = q.1 ∧ q.2.val = p.2.val + 1

/-- A vertical rule is evaluated from the upper site to its lower neighbor. -/
def VerticalNeighbor {n R : ℕ} (p q : Site n R) : Prop :=
  p.2 = q.2 ∧ q.1.val = p.1.val + 1

/-- The forbidden horizontal pairs in the first four rows of the printed Table 1. -/
def horizontalForbidden : Phase → Phase → Bool
  | .unborn, .first | .unborn, .second | .unborn, .dead => true
  | .first, .dead | .second, .dead | .dead, .unborn => true
  | .first, .first | .first, .second | .second, .first | .second, .second => true
  | _, _ => false

/-- The forbidden vertical pairs in the last four rows of the printed Table 1. -/
def verticalForbidden : Phase → Phase → Bool
  | .unborn, .second | .first, .second | .dead, .second => true
  | .first, .unborn | .first, .dead => true
  | .unborn, .dead | .dead, .unborn | .second, .unborn | .dead, .first => true
  | _, _ => false

/-- A shape contains none of the printed forbidden pairs on actual lattice edges. -/
def AvoidsTable {n R : ℕ} (shape : Shape n R) : Prop :=
  (∀ p q, HorizontalNeighbor p q → horizontalForbidden (shape p) (shape q) = false) ∧
  (∀ p q, VerticalNeighbor p q → verticalForbidden (shape p) (shape q) = false)

/-- The one-column down-stage shape satisfies both printed adjacency rules. -/
private theorem down_avoids {n R : ℕ} (r k : ℕ) : AvoidsTable (downShape (n := n) (R := R) r k) := by
  constructor
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨hRow, hCol⟩ := h
    change i = i' at hRow
    change j'.val = j.val + 1 at hCol
    subst i'
    simp only [downShape]
    split_ifs <;> first | rfl | omega
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨hCol, hRow⟩ := h
    change j = j' at hCol
    change i'.val = i.val + 1 at hRow
    subst j'
    simp only [downShape]
    split_ifs <;> first | rfl | omega

/-- The two-column up-stage shape satisfies both printed adjacency rules. -/
private theorem up_avoids {n R : ℕ} (r k : ℕ) : AvoidsTable (upShape (n := n) (R := R) r k) := by
  constructor
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨hRow, hCol⟩ := h
    change i = i' at hRow
    change j'.val = j.val + 1 at hCol
    subst i'
    simp only [upShape]
    split_ifs <;> first | rfl | omega
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨hCol, hRow⟩ := h
    change j = j' at hCol
    change i'.val = i.val + 1 at hRow
    subst j'
    simp only [upShape]
    split_ifs <;> first | rfl | omega

/-- The forward direction of Claim 4.2 holds for every source legal shape. -/
theorem legal_avoids_table {n R : ℕ} {shape : Shape n R} (h : LegalShape shape) : AvoidsTable shape := by
  cases h with
  | downward r k _ _ => exact down_avoids r k
  | upward r k _ _ _ => exact up_avoids r k
  | terminal => exact down_avoids R 0

/-- A constant unborn shape passes every printed local test and is illegal when a row exists. -/
theorem unborn_table_counterexample {n R : ℕ} (hn : 0 < n) :
    let shape : Shape n R := fun _ => .unborn
    AvoidsTable shape ∧ ¬ LegalShape shape := by
  intro shape
  refine ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
  intro h
  obtain ⟨col, hActive, _⟩ := legal_row_active h ⟨0, hn⟩
  simp [shape, Phase.Active] at hActive

/-- A constant dead shape likewise passes every printed local test and is illegal. -/
theorem dead_table_counterexample {n R : ℕ} (hn : 0 < n) :
    let shape : Shape n R := fun _ => .dead
    AvoidsTable shape ∧ ¬ LegalShape shape := by
  intro shape
  refine ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
  intro h
  obtain ⟨col, hActive, _⟩ := legal_row_active h ⟨0, hn⟩
  simp [shape, Phase.Active] at hActive

/-- A legal shape never has a second-phase particle in the output column. -/
theorem legal_last_phase {n R : ℕ} {shape : Shape n R} (h : LegalShape shape) (i : Fin n) :
    shape (i, Fin.last R) ≠ .second := by
  cases h with
  | downward r k hr hk =>
    have h₀ : ¬ R < r := by omega
    have h₁ : R ≠ r := by omega
    simp [downShape, h₀, h₁]
  | upward r k hr hk hkn =>
    have h₀ : ¬ R < r := by omega
    have h₁ : R ≠ r := by omega
    simp only [upShape, Fin.val_last, h₀, h₁, ite_false]
    split_ifs <;> decide
  | terminal =>
    simp [downShape]

/-- The table also accepts a full second-phase output column, one active site per row. -/
theorem final_second_table_counterexample {n R : ℕ} (hn : 0 < n) :
    let shape : Shape n R := downShape R n
    AvoidsTable shape ∧ ¬ LegalShape shape := by
  intro shape
  refine ⟨down_avoids R n, ?_⟩
  intro h
  have hl := legal_last_phase h ⟨0, hn⟩
  have hs : shape (⟨0, hn⟩, Fin.last R) = .second := by
    simp [shape, downShape, hn]
  exact hl hs

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
