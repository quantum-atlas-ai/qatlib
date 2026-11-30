/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LinearOptics10.StockmeyerSrc.ColumnAmplitudes
import Mathlib.Tactic.FinCases

/-! Strict consumer for an asymmetric mode transformation in the one-photon sector. -/

set_option warningAsError true

namespace QatlibTests.Papers.LinearOptics10.ColumnAmplitudes

open scoped Matrix
open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib.Papers.LinearOptics10.StockmeyerSrc
open Qatlib.Papers.LinearOptics10.StockmeyerSrc
open FockModel

private def photon (i : Fin 2) : FockOccupation 2 1 :=
  ⟨fun j => if j = i then 1 else 0, by fin_cases i <;> decide⟩

private def rotation : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else 0

/-- Selecting a slot of a single-photon occupation gives its occupied mode. -/
private theorem photon_row (i : Fin 2) : rowAt (photon i) 0 = i := by
  have h := FockExpansion.pickCount (photon i) i
  change (Finset.univ.filter (fun k : Fin 1 => rowAt (photon i) k = i)).card =
    ((photon i).val i).val at h
  by_contra hne
  have he : (Finset.univ.filter (fun k : Fin 1 => rowAt (photon i) k = i)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    rw [show k = 0 from Subsingleton.elim _ _] at hk
    exact hne (Finset.mem_filter.mp hk).2
  rw [he] at h
  simp [photon] at h

example : fockInner (basisCoeff (photon 1)) (phi rotationᵀ (basisCoeff (photon 0))) = 1 := by
  rw [← (permanent_eq_polynomial_pair_and_amplitude rotation (photon 1) (photon 0)).1,
    Matrix.permanent_eq_elem_of_subsingleton _ 0]
  simp [occupationMatrix, photon_row, rotation]

end QatlibTests.Papers.LinearOptics10.ColumnAmplitudes
