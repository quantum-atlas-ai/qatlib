/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.StateTesting26.MainResults.Channels.LudersChannel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Qatlib.Papers.StateTesting26.MainResults.Channels
open Qatlib.Papers.StateTesting26.MainResults.Model

open scoped BigOperators ComplexOrder

noncomputable section

/-- The only projective measurement on a one-dimensional space: its single
projector is the identity. -/
private def trivialMeas : ProjMeasOn PUnit 1 where
  proj _ := 1
  isproj _ := ⟨Matrix.PosSemidef.one, by simp, by simp⟩
  orthogonal i j h := by
    fin_cases i
    fin_cases j
    exact absurd rfl h
  complete := by simp

/-- The Lüders channel of the one-dimensional measurement is the identity. -/
example (X : Matrix PUnit PUnit ℂ) : ludersOn trivialMeas X = X := by
  simp [ludersOn, trivialMeas]

/-- On two registers of two levels, the single component of the standard-basis
measurement deletes the off-diagonal entries and keeps the diagonal of an
explicit matrix. -/
example :
    inducedChannel (d := 2) (m := 1) (stdBasisMeas (Fin (1 + 1) → Fin 2)) (by norm_num)
        (![![1, 2], ![3, 4]] : Matrix (Fin 2) (Fin 2) ℂ) = ![![1, 0], ![0, 4]] := by
  have h := inducedChannel_stdBasis (d := 2) (m := 1) (by norm_num)
    (![![1, 2], ![3, 4]] : Matrix (Fin 2) (Fin 2) ℂ)
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- The traceless matrix with entries `1` and `-1` is an eigenvector with
eigenvalue one for the single component on two registers of two levels. -/
example :
    inducedChannel (d := 2) (m := 1) (stdBasisMeas (Fin (1 + 1) → Fin 2)) (by norm_num) signDiag =
      signDiag :=
  signDiag_inducedChannel_stdBasis

/-- Replacing the average in Eq. (6.26) by the first-register component
gives `tr(A · H̃_{1,1}(A)) = 2` and a proposed upper bound of `1`. -/
example :
    ¬ (((signDiag * inducedChannel (d := 2) (m := 1) (stdBasisMeas (Fin (1 + 1) → Fin 2))
        (by norm_num) signDiag).trace : ℂ).re ≤
      (1 / (2 : ℝ)) * ((signDiag * signDiag).trace : ℂ).re) :=
  inducedChannel_stdBasis_violates_trace_bound
