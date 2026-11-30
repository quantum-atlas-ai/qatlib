/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.StabilizerSim04.MainResults.Basic

@[expose] public section

/-!
# The overwritten row in random stabilizer measurement

In [AaronsonGottesman2004], §III, Case I, the printed loop can send the
destabilizer paired with the pivot to `rowsum`. Its product need not have a
one-bit phase. The examples use the four-phase extension of the existing
tableau product to inspect that intermediate and then discard the write.
-/

namespace Qatlib.Papers.StabilizerSim04.MainResults

open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign
open Qatlib.Concepts.PauliClifford.PauliAlgebra.CliffordTableauConstruction
open Qatlib.Papers.StabilizerSim04.MainResults

/-- The phase-four interpretation of the printed Case I loop on a row other than the pivot. -/
def measurementRowsum {n : ℕ} (a : Fin n) (pivot row : Row n) : Row n :=
  if row.x a then pivot.mul row else row

/-- Case I completes the update from the original pivot and the selected signed Z outcome.
With `skipPartner`, the loop also excludes the pivot's paired destabilizer. -/
def measurementCaseI {n : ℕ} (D S : Tableau n n) (a p : Fin n)
    (outcomePositive skipPartner : Bool) : Tableau n n × Tableau n n :=
  let pivot := S p
  let dest := fun j =>
    if skipPartner && decide (j = p) then D j else measurementRowsum a pivot (D j)
  (Function.update dest p pivot,
    fun j => if j = p then encode (signedMeasuredPauli (ZAt a) outcomePositive)
      else measurementRowsum a pivot (S j))

/-- Skipping the paired destabilizer leaves the completed doubled tableau unchanged,
when the printed loop is interpreted with all four Pauli phases. -/
theorem measurement_case_i_skip_partner {n : ℕ} (D S : Tableau n n) (a p : Fin n)
    (outcomePositive : Bool) :
    measurementCaseI D S a p outcomePositive true =
      measurementCaseI D S a p outcomePositive false := by
  apply Prod.ext
  · funext j
    by_cases hj : j = p <;> simp [measurementCaseI, Function.update, hj]
  · rfl

/-- A surviving row which commutes with the Hermitian pivot stays in the one-bit phase domain. -/
theorem measurement_rowsum_of_commuting {n : ℕ} (a : Fin n) (pivot row : Row n)
    (hp : IsHermitianPauli pivot.decode) (hr : IsHermitianPauli row.decode)
    (hc : pauliCommute pivot.decode row.decode) :
    IsHermitianPauli (measurementRowsum a pivot row).decode := by
  unfold measurementRowsum
  split
  · rw [decode_mul]
    exact mul_herm_comm_herm hp hr ((op_commute_iff_symplecticVec_form_zero _ _).mpr hc)
  · exact hr

/-- The paired destabilizer's printed update after a one-qubit Clifford word. -/
def oneQubitRowsum (gates : List (CliffordGate 1)) : Row 1 :=
  measurementRowsum 0 (run gates (standardStabilizer 1) 0)
    (run gates (standardDestabilizer 1) 0)

/-- Starting from the standard one-qubit tableau, S followed by H yields the product
`X*(-Y) = -iZ` in the printed loop. Replacing S by its inverse yields `X*Y = iZ`. -/
theorem measurement_rowsum_one_qubit_odd_phase :
    oneQubitRowsum [.S 0, .H 0] = ⟨fun _ => false, fun _ => true, 3⟩ ∧
    oneQubitRowsum [.S 0, .S 0, .S 0, .H 0] = ⟨fun _ => false, fun _ => true, 1⟩ := by
  constructor <;> apply Row.ext
  all_goals first | rfl | (funext k; fin_cases k; rfl)

/-- In the two-qubit example the printed loop produces `-i Z⊗Z` in the paired row.
Skipping it copies the original `X⊗I` pivot, still updates the surviving stabilizer
to `I⊗X`, and installs either signed `Z⊗I` measurement row. -/
theorem measurement_case_i_two_qubit (outcomePositive : Bool) :
    let gates : List (CliffordGate 2) := [.S 0, .H 0, .H 1, .CNOT 1 0]
    let D := run gates (standardDestabilizer 2)
    let S := run gates (standardStabilizer 2)
    let T := measurementCaseI D S 0 0 outcomePositive true
    measurementRowsum 0 (S 0) (D 0) = ⟨fun _ => false, fun _ => true, 3⟩ ∧
      T.1 0 = standardDestabilizer 2 0 ∧
      T.2 1 = standardDestabilizer 2 1 ∧
      T.2 0 = { standardStabilizer 2 0 with phase := if outcomePositive then 0 else 2 } := by
  cases outcomePositive <;> dsimp only <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Row.ext
  all_goals first | rfl | (funext k; fin_cases k <;> rfl)

end Qatlib.Papers.StabilizerSim04.MainResults
