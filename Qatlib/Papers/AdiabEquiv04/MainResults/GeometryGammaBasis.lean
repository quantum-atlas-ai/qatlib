/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryArrangedUnitary
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryHistoryInput
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryHistoryBasis

@[expose] public section

/-!
# The input-labelled basis of the geometrical clock

The history vectors of [AharonovEtAl2007Adiabatic], §4.3, use a
different logical basis at each physical time. Its columns are
given by the actual arranged circuit prefixes. The change of
basis acts on individual time blocks by two prefix matrices.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- A bounded geometrical clock time and a logical basis word. -/
abbrev HistoryCoord (n R : ℕ) := Fin (clockLength n R + 1) × CompBasis n

/-- The indicated physical legal word with data in the computational basis. -/
def legalWord {n R : ℕ} (hn : 0 < n) (a : HistoryCoord n R) : Basis n R :=
  (legalWordEquiv hn a).val

/-- The columns change input labels to the computational amplitudes at each physical time. -/
def gammaCoords {n R : ℕ} (C : ArrangedCircuit n R) :
    Matrix (HistoryCoord n R) (HistoryCoord n R) ℂ :=
  fun a b => if a.1 = b.1 then C.prefixMatrix b.1.val a.2 b.2 else 0

/-- The computational amplitudes of the source gamma vector are precisely its basis-change column. -/
theorem gamma_coord_entry {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (a b : HistoryCoord n R) :
    geometryGamma hn C b.1 b.2 (legalWord hn a) = gammaCoords C a b := by
  classical
  rcases a with ⟨t, x⟩
  rcases b with ⟨u, y⟩
  change geometryGamma hn C u y (placeBits (clockShape t) x) =
    if t = u then C.prefixMatrix u.val x y else 0
  by_cases h : t = u
  · subst u
    unfold geometryGamma liftToTime
    rw [dite_eq_left (shape_place_bits _ _), ite_eq_left rfl]
    rw [C.logical_history_coord]
    let e := shapeFiberEquiv (clock_shape_legal hn t)
    exact congrArg (fun z => C.prefixMatrix t.val z y) (e.symm_apply_apply x)
  · have hshape : shapeOf (placeBits (clockShape t) x) ≠ clockShape u := by
      rw [shape_place_bits]
      exact fun he => h (clock_shape_injective hn he)
    exact (geometry_gamma_sector hn C u y _ hshape).trans (ite_eq_right h).symm

/-- Select one data-space matrix block between two clock times. -/
def historyBlock {n R : ℕ} (M : Matrix (HistoryCoord n R) (HistoryCoord n R) ℂ)
    (t u : Fin (clockLength n R + 1)) : Matrix (CompBasis n) (CompBasis n) ℂ :=
  M.submatrix (fun x => (t, x)) (fun y => (u, y))

/-- Left multiplication by the adjoint gamma change uses the prefix at the row time. -/
theorem adj_gamma_mul_block {n R : ℕ} (C : ArrangedCircuit n R)
    (M : Matrix (HistoryCoord n R) (HistoryCoord n R) ℂ) (t u : Fin (clockLength n R + 1)) :
    historyBlock ((gammaCoords C)ᴴ * M) t u = (C.prefixMatrix t.val)ᴴ * historyBlock M t u := by
  classical
  ext x y
  simp only [historyBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · simp only [gammaCoords, ite_true]
  · intro v _ hv
    exact Finset.sum_eq_zero fun z _ => by simp [gammaCoords, hv]
  · simp

/-- Right multiplication by the gamma change uses the prefix at the column time. -/
theorem mul_gamma_block {n R : ℕ} (C : ArrangedCircuit n R)
    (M : Matrix (HistoryCoord n R) (HistoryCoord n R) ℂ) (t u : Fin (clockLength n R + 1)) :
    historyBlock (M * gammaCoords C) t u = historyBlock M t u * C.prefixMatrix u.val := by
  classical
  ext x y
  simp only [historyBlock, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · simp only [gammaCoords, ite_true]
  · intro v _ hv
    exact Finset.sum_eq_zero fun z _ => by simp [gammaCoords, hv]
  · simp

/-- The gammas give a unitary change of the complete legal time and data basis. -/
theorem gamma_coords_unitary {n R : ℕ} (C : ArrangedCircuit n R) :
    gammaCoords C ∈ Matrix.unitaryGroup (HistoryCoord n R) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  rcases a with ⟨t, x⟩
  rcases b with ⟨u, y⟩
  change historyBlock ((gammaCoords C)ᴴ * gammaCoords C) t u x y = _
  rw [adj_gamma_mul_block]
  by_cases h : t = u
  · subst u
    have hb : historyBlock (gammaCoords C) t t = C.prefixMatrix t.val := by
      ext i j
      simp only [historyBlock, Matrix.submatrix_apply, gammaCoords, ite_true]
    have hp := (Matrix.mem_unitaryGroup_iff').mp (C.prefix_unitary t.val)
    rw [Matrix.star_eq_conjTranspose] at hp
    rw [hb, hp]
    simp [Matrix.one_apply]
  · have hb : historyBlock (gammaCoords C) t u = 0 := by
      ext i j
      simp only [historyBlock, Matrix.submatrix_apply, gammaCoords, ite_eq_right h, Matrix.zero_apply]
    rw [hb, Matrix.mul_zero]
    simp [h]

/-- Compression in the source gamma basis uses the actual legal words and the arranged prefixes. -/
def gammaCompression {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (H : Hamiltonian (Basis n R)) : Matrix (HistoryCoord n R) (HistoryCoord n R) ℂ :=
  (gammaCoords C)ᴴ * H.mat.submatrix (legalWord hn) (legalWord hn) * gammaCoords C

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
