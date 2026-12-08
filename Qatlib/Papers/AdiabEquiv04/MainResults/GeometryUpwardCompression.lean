/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryUpwardTransfer

@[expose] public section

/-!
# The exact compression of an interior return-step Hamiltonian

The two vertical projectors and the two horizontal transition
directions in [AharonovEtAl2007Adiabatic], arXiv v2, §4.4.2,
compress to the ordinary adjacent-clock propagation block with
identity on the logical data. This treats the interior upward case.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- On legal shapes the physical word represents its shape and the logical
computational word without losing information. -/
theorem legal_place_bits_eq {n R : ℕ} {s t : Shape n R} (hs : LegalShape s)
    (x y : CompBasis n) :
    placeBits s x = placeBits t y ↔ s = t ∧ x = y := by
  constructor
  · intro h
    have hst := congrArg shapeOf h
    rw [shape_place_bits, shape_place_bits] at hst
    revert h
    subst t
    intro h
    exact ⟨rfl, (shapeFiberEquiv hs).injective (Subtype.ext h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

namespace InteriorUpward

/-- The first diagonal sum in the printed middle return step. -/
def upwardBeforeProj {n R : ℕ} (step : InteriorUpward n R) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact basisProj fun w => step.BeforeTest (shapeOf w)

/-- The second diagonal sum in the printed middle return step. -/
def upwardAfterProj {n R : ℕ} (step : InteriorUpward n R) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact basisProj fun w => step.AfterTest (shapeOf w)

/-- The actual interior upward block has the two paper projectors and the Hermitian movement pair. -/
def upwardPropagation {n R : ℕ} (step : InteriorUpward n R) : Hamiltonian (Basis n R) := by
  classical
  refine ⟨step.upwardBeforeProj + step.upwardAfterProj - step.upwardTransfer - step.upwardTransferᴴ, ?_⟩
  rw [sub_sub]
  exact ((basisProj_isHermitian _).add (basisProj_isHermitian _)).sub
    (Matrix.isHermitian_add_transpose_self _)

/-- The old-column projection is diagonal on precisely the preceding legal fiber. -/
theorem before_proj_legal {n R : ℕ} (step : InteriorUpward n R) (s t : Shape n R)
    (hs : LegalShape s) (x y : CompBasis n) :
    step.upwardBeforeProj (placeBits s x) (placeBits t y) =
      if (s = t ∧ x = y) ∧ s = step.beforeShape then 1 else 0 := by
  classical
  unfold upwardBeforeProj basisProj
  have hShape : step.BeforeTest (shapeOf (placeBits s x)) ↔ s = step.beforeShape := by
    rw [shape_place_bits]
    exact step.before_test_iff s hs
  exact ite_congr (propext (and_congr (legal_place_bits_eq hs x y) hShape)) (fun _ => rfl) (fun _ => rfl)

/-- The new-column projection is diagonal on precisely the following legal fiber. -/
theorem after_proj_legal {n R : ℕ} (step : InteriorUpward n R) (s t : Shape n R)
    (hs : LegalShape s) (x y : CompBasis n) :
    step.upwardAfterProj (placeBits s x) (placeBits t y) =
      if (s = t ∧ x = y) ∧ s = step.afterShape then 1 else 0 := by
  classical
  unfold upwardAfterProj basisProj
  have hShape : step.AfterTest (shapeOf (placeBits s x)) ↔ s = step.afterShape := by
    rw [shape_place_bits]
    exact step.after_test_iff s hs
  exact ite_congr (propext (and_congr (legal_place_bits_eq hs x y) hShape)) (fun _ => rfl) (fun _ => rfl)

/-- In legal fibers the horizontal operator is a single forward clock step with unchanged bits. -/
theorem transfer_legal_entry {n R : ℕ} (step : InteriorUpward n R) (s t : Shape n R)
    (hs : LegalShape s) (ht : LegalShape t) (x y : CompBasis n) :
    step.upwardTransfer (placeBits s x) (placeBits t y) =
      if (s = step.afterShape ∧ t = step.beforeShape) ∧ x = y then 1 else 0 := by
  classical
  by_cases hst : s = step.afterShape ∧ t = step.beforeShape
  · obtain ⟨rfl, rfl⟩ := hst
    simpa using step.transfer_on_codes x y
  · have hnone : ¬ step.TransferMatch (placeBits s x) (placeBits t y) := by
      intro h
      have ht' : LegalShape (shapeOf (placeBits s x)) := by simpa only [shape_place_bits] using hs
      have hs' : LegalShape (shapeOf (placeBits t y)) := by simpa only [shape_place_bits] using ht
      have hpair := step.transfer_match_shapes _ _ ht' hs' h
      rw [shape_place_bits, shape_place_bits] at hpair
      exact hst hpair
    simp [upwardTransfer, hnone, hst]

/-- The exact legal-coordinate entries of the ideal two-slice identity propagation term. -/
def upwardClockEntry {n R : ℕ} (step : InteriorUpward n R) (s t : Shape n R)
    (x y : CompBasis n) : ℂ := by
  classical
  exact (if (s = t ∧ x = y) ∧ s = step.beforeShape then 1 else 0) +
    (if (s = t ∧ x = y) ∧ s = step.afterShape then 1 else 0) -
    (if (s = step.afterShape ∧ t = step.beforeShape) ∧ x = y then 1 else 0) -
    (if (t = step.afterShape ∧ s = step.beforeShape) ∧ y = x then 1 else 0)

/-- The paper's four propagation contributions are exact on arbitrary legal fibers. -/
theorem upward_legal_entry {n R : ℕ} (step : InteriorUpward n R) (s t : Shape n R)
    (hs : LegalShape s) (ht : LegalShape t) (x y : CompBasis n) :
    step.upwardPropagation.mat (placeBits s x) (placeBits t y) = step.upwardClockEntry s t x y := by
  classical
  simp only [upwardPropagation, Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    step.before_proj_legal s t hs, step.after_proj_legal s t hs,
    step.transfer_legal_entry s t hs ht, step.transfer_legal_entry t s ht hs, upwardClockEntry]
  split <;> simp_all

/-- Claim 4.4 for an interior upward step, as an equality of the legal coordinate matrices. -/
theorem upward_legal_compression {n R : ℕ} (step : InteriorUpward n R) :
    let embed : {s : Shape n R // LegalShape s} × CompBasis n → Basis n R :=
      fun label => placeBits label.1.val label.2
    step.upwardPropagation.mat.submatrix embed embed =
      fun a b => step.upwardClockEntry a.1.val b.1.val a.2 b.2 := by
  intro embed
  funext a b
  exact step.upward_legal_entry a.1.val b.1.val a.1.prop b.1.prop a.2 b.2

end InteriorUpward
end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
