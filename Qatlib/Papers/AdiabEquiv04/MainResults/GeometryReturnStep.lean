/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockSteps
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryUpwardDiagonals

@[expose] public section

/-!
# All printed upward movements and their boundary tests

[AharonovEtAl2007Adiabatic], arXiv v2, §4.4.2, uses the same
horizontal transfer throughout the upward sweep. At its first step
the old-column check uses one site. At its last step the new-column
check uses one site. The printed special terms require two rows.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- A printed return step on the lattice, including the two boundary movements. -/
structure ReturnStep (n R : ℕ) where
  /-- The outgoing round column. -/
  round : Fin R
  /-- The one-based number of rows moved by the end of this step. -/
  count : ℕ
  /-- There is at least one moved row. -/
  countPos : 0 < count
  /-- The movement remains within the round. -/
  countLe : count ≤ n
  /-- The endpoint operators printed in the paper use two rows. -/
  height : 2 ≤ n

namespace ReturnStep

/-- The zero-based logical row moved by this return step. -/
def row {n R : ℕ} (s : ReturnStep n R) : Fin n :=
  ⟨n - s.count, by have := s.countPos; have := s.countLe; omega⟩

/-- The outgoing horizontal site. -/
def fromSite {n R : ℕ} (s : ReturnStep n R) : Site n R := (s.row, s.round.castSucc)

/-- The incoming horizontal site. -/
def toSite {n R : ℕ} (s : ReturnStep n R) : Site n R := (s.row, s.round.succ)

/-- The old-column neighbor below the moving row, when that row exists. -/
def lowerSite {n R : ℕ} (s : ReturnStep n R) (h : 1 < s.count) : Site n R :=
  (⟨n - s.count + 1, by have := s.countLe; omega⟩, s.round.castSucc)

/-- The new-column neighbor above the moving row. -/
def upperSite {n R : ℕ} (s : ReturnStep n R) : Site n R :=
  (⟨s.row.val - 1, (Nat.sub_le _ _).trans_lt s.row.isLt⟩, s.round.succ)

/-- The horizontal pair is always a lattice edge. -/
theorem horizontal_edge {n R : ℕ} (s : ReturnStep n R) :
    HorizontalNeighbor s.fromSite s.toSite := ⟨rfl, rfl⟩

/-- The old-column pair is vertical whenever the before test uses two sites. -/
theorem lower_edge {n R : ℕ} (s : ReturnStep n R) (h : 1 < s.count) :
    VerticalNeighbor s.fromSite (s.lowerSite h) := ⟨rfl, rfl⟩

/-- The new-column pair is vertical whenever the after test uses two sites. -/
theorem upper_edge {n R : ℕ} (s : ReturnStep n R) (h : s.count < n) :
    VerticalNeighbor s.upperSite s.toSite := by
  refine ⟨rfl, ?_⟩
  change n - s.count = n - s.count - 1 + 1
  omega

/-- The geometry just before this movement, including the zero-move shape. -/
def beforeShape {n R : ℕ} (s : ReturnStep n R) : Shape n R :=
  upShape s.round.val (s.count - 1)

/-- The geometry just after this movement, including the completed round. -/
def afterShape {n R : ℕ} (s : ReturnStep n R) : Shape n R :=
  upShape s.round.val s.count

/-- The just-before shape is legal at every return step. -/
theorem before_legal {n R : ℕ} (s : ReturnStep n R) : LegalShape s.beforeShape := by
  have hp := s.countPos
  have hl := s.countLe
  unfold beforeShape
  by_cases h : s.count = 1
  · rw [h, show 1 - 1 = 0 by decide, up_zero_eq_down_full]
    exact LegalShape.downward _ _ s.round.isLt le_rfl
  · exact LegalShape.upward _ _ s.round.isLt (by omega) (by omega)

/-- The just-after shape is legal, including the initial shape of the next column. -/
theorem after_legal {n R : ℕ} (s : ReturnStep n R) : LegalShape s.afterShape := by
  have hl := s.countLe
  have hp := s.countPos
  have hround := s.round.isLt
  unfold afterShape
  by_cases h : s.count = n
  · rw [h, up_full_eq_next_down]
    by_cases hr : s.round.val + 1 = R
    · rw [hr]
      exact LegalShape.terminal
    · exact LegalShape.downward _ 0 (by omega) (Nat.zero_le _)
  · exact LegalShape.upward _ _ s.round.isLt (by omega) (by omega)

/-- The old-column check uses only the moved site at the first movement. -/
def BeforeTest {n R : ℕ} (s : ReturnStep n R) (shape : Shape n R) : Prop :=
  shape s.fromSite = .second ∧ ∀ h : 1 < s.count, shape (s.lowerSite h) = .dead

/-- The new-column check uses only the moved site at the last movement. -/
def AfterTest {n R : ℕ} (s : ReturnStep n R) (shape : Shape n R) : Prop :=
  shape s.toSite = .first ∧ (s.count < n → shape s.upperSite = .unborn)

/-- At an interior index these are the same coordinates as the separately verified original middle step. -/
def toInterior {n R : ℕ} (s : ReturnStep n R) (hfirst : 1 < s.count) (hlast : s.count < n) :
    InteriorUpward n R :=
  ⟨s.round, s.count, hfirst, hlast⟩

/-- The two generic before checks reduce to the original middle-step pair. -/
theorem before_test_eq_interior {n R : ℕ} (s : ReturnStep n R)
    (hfirst : 1 < s.count) (hlast : s.count < n) (shape : Shape n R) :
    s.BeforeTest shape ↔ (s.toInterior hfirst hlast).BeforeTest shape := by
  exact ⟨fun h => ⟨h.1, h.2 hfirst⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- The two generic after checks reduce to the original middle-step pair. -/
theorem after_test_eq_interior {n R : ℕ} (s : ReturnStep n R)
    (hfirst : 1 < s.count) (hlast : s.count < n) (shape : Shape n R) :
    s.AfterTest shape ↔ (s.toInterior hfirst hlast).AfterTest shape := by
  constructor
  · intro h
    exact ⟨h.2 hlast, h.1⟩
  · intro h
    exact ⟨h.2, fun _ => h.1⟩

end ReturnStep
end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
