/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Real coordinates of the triangular tomography chart

[AltTMatrix14], Appendix A, Eq. (A.1), uses one real coordinate
per diagonal entry and two per strict-upper triangular entry of Form B.
The diagonal includes the overall scale of the unnormalized factor.
-/

@[expose] public section

namespace Qatlib.Papers.AltTMatrix14.Coordinates

/-- A diagonal entry or a real or imaginary coordinate of a strict-upper entry. -/
abbrev TCoordinate (d : ℕ) :=
  Fin d ⊕ ({ij : Fin d × Fin d // ij.1 < ij.2} × Bool)

/-- Pack the triangular real coordinates into a full square grid using the two orientations
of each off-diagonal pair. -/
def coordinateGrid (d : ℕ) : TCoordinate d ≃ Fin d × Fin d where
  toFun
    | .inl i => (i, i)
    | .inr (ij, false) => ij.val
    | .inr (ij, true) => ij.val.swap
  invFun ij :=
    if h : ij.1 < ij.2 then .inr (⟨ij, h⟩, false)
    else if h' : ij.2 < ij.1 then .inr (⟨ij.swap, h'⟩, true)
    else .inl ij.1
  left_inv x := by
    rcases x with i | ⟨⟨⟨i, j⟩, hij⟩, bit⟩
    · simp
    · cases bit
      · simp [hij]
      · simp [hij, not_lt_of_ge hij.le]
  right_inv ij := by
    rcases ij with ⟨i, j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp
    · simp [h, not_lt_of_ge h.le]

/-- Decode the Form B coordinates into the upper-triangular complex matrix. -/
def chartMatrix {d : ℕ} (u : TCoordinate d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if h : i < j then
      ⟨u (.inr (⟨(i, j), h⟩, false)), u (.inr (⟨(i, j), h⟩, true))⟩
    else if i = j then ⟨u (.inl i), 0⟩ else 0

/-- Each independent input coordinate can be recovered from the actual triangular factor. -/
theorem chart_matrix_injective (d : ℕ) :
    Function.Injective (chartMatrix (d := d)) := by
  intro u v heq
  funext c
  rcases c with i | ⟨⟨⟨i, j⟩, hij⟩, b⟩
  · have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i i).re) heq
    simpa [chartMatrix] using h
  · cases b
    · have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i j).re) heq
      simpa only [chartMatrix, Matrix.of_apply, dite_eq_left hij] using h
    · have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i j).im) heq
      simpa only [chartMatrix, Matrix.of_apply, dite_eq_left hij] using h

/-- An n-qubit triangular factor has exactly \(4^n\) real scalar coordinates. -/
theorem qubit_coordinate_count (n : ℕ) :
    Fintype.card (TCoordinate (2 ^ n)) = 4 ^ n := by
  rw [Fintype.card_congr (coordinateGrid (2 ^ n)), Fintype.card_prod, Fintype.card_fin,
    ← mul_pow, show (2 : ℕ) * 2 = 4 by decide]

end Qatlib.Papers.AltTMatrix14.Coordinates
