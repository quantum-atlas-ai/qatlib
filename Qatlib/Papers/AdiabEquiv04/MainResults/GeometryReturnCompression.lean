/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryReturnTransfer
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryUpwardCompression

@[expose] public section

/-!
# Exact compression of the complete upward return

The first, middle and last terms of arXiv:quant-ph/0405098v2,
§4.4.2, pp. 25–26 give the same adjacent-clock propagation on the
legal coordinates. At the outer boundaries the corresponding
two-site diagonal test is replaced by the stated one-site test.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
namespace ReturnStep

/-- The first diagonal sum in the printed return step. -/
def beforeProjector {n R : ℕ} (step : ReturnStep n R) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact basisProj fun w => step.BeforeTest (shapeOf w)

/-- The second diagonal sum in the printed return step. -/
def afterProjector {n R : ℕ} (step : ReturnStep n R) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact basisProj fun w => step.AfterTest (shapeOf w)

/-- The complete source upward block has the two paper projectors and the Hermitian movement pair. -/
def propagation {n R : ℕ} (step : ReturnStep n R) : Hamiltonian (Basis n R) := by
  classical
  refine ⟨step.beforeProjector + step.afterProjector - step.forwardTransfer - step.forwardTransferᴴ, ?_⟩
  rw [sub_sub]
  exact ((basisProj_isHermitian _).add (basisProj_isHermitian _)).sub
    (Matrix.isHermitian_add_transpose_self _)

/-- The old-column projection is diagonal on precisely the preceding legal fiber. -/
theorem before_proj_legal {n R : ℕ} (step : ReturnStep n R) (s t : Shape n R)
    (hs : LegalShape s) (x y : CompBasis n) :
    step.beforeProjector (placeBits s x) (placeBits t y) =
      if (s = t ∧ x = y) ∧ s = step.beforeShape then 1 else 0 := by
  classical
  unfold beforeProjector basisProj
  have hShape : step.BeforeTest (shapeOf (placeBits s x)) ↔ s = step.beforeShape := by
    rw [shape_place_bits]
    exact step.before_test_iff s hs
  exact ite_congr (propext (and_congr (legal_place_bits_eq hs x y) hShape)) (fun _ => rfl) (fun _ => rfl)

/-- The new-column projection is diagonal on precisely the following legal fiber. -/
theorem after_proj_legal {n R : ℕ} (step : ReturnStep n R) (s t : Shape n R)
    (hs : LegalShape s) (x y : CompBasis n) :
    step.afterProjector (placeBits s x) (placeBits t y) =
      if (s = t ∧ x = y) ∧ s = step.afterShape then 1 else 0 := by
  classical
  unfold afterProjector basisProj
  have hShape : step.AfterTest (shapeOf (placeBits s x)) ↔ s = step.afterShape := by
    rw [shape_place_bits]
    exact step.after_test_iff s hs
  exact ite_congr (propext (and_congr (legal_place_bits_eq hs x y) hShape)) (fun _ => rfl) (fun _ => rfl)

/-- In legal fibers the horizontal operator is a single forward clock step with unchanged bits. -/
theorem transfer_legal_entry {n R : ℕ} (step : ReturnStep n R) (s t : Shape n R)
    (hs : LegalShape s) (ht : LegalShape t) (x y : CompBasis n) :
    step.forwardTransfer (placeBits s x) (placeBits t y) =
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
    simp [forwardTransfer, hnone, hst]

/-- The exact legal-coordinate entries of the ideal two-slice identity propagation term. -/
def clockEntry {n R : ℕ} (step : ReturnStep n R) (s t : Shape n R)
    (x y : CompBasis n) : ℂ := by
  classical
  exact (if (s = t ∧ x = y) ∧ s = step.beforeShape then 1 else 0) +
    (if (s = t ∧ x = y) ∧ s = step.afterShape then 1 else 0) -
    (if (s = step.afterShape ∧ t = step.beforeShape) ∧ x = y then 1 else 0) -
    (if (t = step.afterShape ∧ s = step.beforeShape) ∧ y = x then 1 else 0)

/-- The paper's four propagation contributions are exact on arbitrary legal fibers. -/
theorem legal_entry {n R : ℕ} (step : ReturnStep n R) (s t : Shape n R)
    (hs : LegalShape s) (ht : LegalShape t) (x y : CompBasis n) :
    step.propagation.mat (placeBits s x) (placeBits t y) = step.clockEntry s t x y := by
  classical
  simp only [propagation, Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    step.before_proj_legal s t hs, step.after_proj_legal s t hs,
    step.transfer_legal_entry s t hs ht, step.transfer_legal_entry t s ht hs, clockEntry]
  split <;> simp_all

/-- Claim 4.4 for every printed upward step, as an equality of the legal coordinate matrices. -/
theorem legal_compression {n R : ℕ} (step : ReturnStep n R) :
    let embed : {s : Shape n R // LegalShape s} × CompBasis n → Basis n R :=
      fun label => placeBits label.1.val label.2
    step.propagation.mat.submatrix embed embed =
      fun a b => step.clockEntry a.1.val b.1.val a.2 b.2 := by
  intro embed
  funext a b
  exact step.legal_entry a.1.val b.1.val a.1.prop b.1.prop a.2 b.2

private theorem basis_proj_congr {ι : Type} [DecidableEq ι]
    {p q : ι → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q a) :
    basisProj p = basisProj q := by
  funext a b
  exact ite_congr (propext (and_congr Iff.rfl (h a))) (fun _ => rfl) (fun _ => rfl)

/-- The first source term uses precisely the one-site old-column projector on the full basis. -/
theorem first_before_projector {n R : ℕ} (step : ReturnStep n R) (h : step.count = 1) :
    step.beforeProjector =
      basisProj (fun w : Basis n R => shapeOf w step.fromSite = .second) := by
  classical
  apply basis_proj_congr
  intro w
  exact step.first_before_single h (shapeOf w)

/-- The last source term uses precisely the one-site new-column projector on the full basis. -/
theorem last_after_projector {n R : ℕ} (step : ReturnStep n R) (h : step.count = n) :
    step.afterProjector =
      basisProj (fun w : Basis n R => shapeOf w step.toSite = .first) := by
  classical
  apply basis_proj_congr
  intro w
  exact step.last_after_single h (shapeOf w)

/-- In the interior this is exactly the previously verified physical matrix on all words. -/
theorem propagation_eq_interior {n R : ℕ} (step : ReturnStep n R)
    (hf : 1 < step.count) (hl : step.count < n) :
    step.propagation.mat = (step.toInterior hf hl).upwardPropagation.mat := by
  classical
  have hbefore : step.beforeProjector = (step.toInterior hf hl).upwardBeforeProj := by
    apply basis_proj_congr
    intro w
    exact step.before_test_eq_interior hf hl (shapeOf w)
  have hafter : step.afterProjector = (step.toInterior hf hl).upwardAfterProj := by
    apply basis_proj_congr
    intro w
    exact step.after_test_eq_interior hf hl (shapeOf w)
  simp only [propagation, InteriorUpward.upwardPropagation, hbefore, hafter,
    step.transfer_eq_interior hf hl]

end ReturnStep
end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
