module

import Qatlib.Concepts.CodingDecoding.CssRecovery.CosetEncoder
import Qatlib.Papers.CssCodeCS96.Construction.Steane
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Compiled CSS recovery regression

The three-wire example encodes one logical qubit alongside a Bell pair
checked by both XX and ZZ. The Steane example uses a genuine distance-three
code to exercise the radius-one correctness theorem.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.CssCompiledRecoveryRegression

open Qatlib.Concepts.CodingDecoding.CssRecovery
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.ErrorCorrection.Recovery
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.CssCodeCS96.Construction
open scoped Matrix

/-- Two commuting checks act on a Bell pair and leave the third wire logical. -/
private def bellPairCode : CssData (Fin 3) (Fin 1) (Fin 1) where
  hX := !![1, 1, 0]
  hZ := !![1, 1, 0]
  hcompat := by decide

/-- Copy the uniform bit to both Bell wires and the logical bit to the third wire. -/
private def bellCoordinates : CosetCoordinates bellPairCode 1 1 where
  forward := !![0, 1; 0, 1; 1, 0]
  backward := !![0, 0, 1; 1, 0, 0]
  leftInverse := by decide
  zKernel := by decide
  xRows := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨1, by decide⟩

example : extractionGateCount bellPairCode = 10 := by decide

example (b : Bits 1) : cosetColumn bellCoordinates b ∈ cssCodespace bellPairCode :=
  cosetColumn_mem_codespace bellCoordinates b

example : coeffInner (cosetColumn bellCoordinates 0) (cosetColumn bellCoordinates 1) = 0 := by
  rw [cosetColumn_orthonormal, ite_eq_right (by decide)]

example : parityRun (checkWord bellCoordinates.backward)
    (parityRun (checkWord bellCoordinates.forward) (Fin.append (1 : Bits 1) (1 : Bits 1), 0)).swap =
    ((1 : Bits 3), 0) :=
  (cosetEncoder_run bellCoordinates (1, 1)).trans (by decide)

/-- The first Bell-pair ancilla is toggled at the first actual X-check CNOT. -/
private def firstReadoutFault :
    Fin (checkWord bellPairCode.hX).length → ZMod 2 × ZMod 2 := fun _ => (0, 1)

example :
    localDisplacement (checkWord bellPairCode.hX) firstReadoutFault {⟨0, by decide⟩} = (0, 1) := by
  decide

example : pauliSyndrome bellPairCode (exhaustiveCorrection bellPairCode (1, 1)) = (1, 1) := by decide

example : CorrectsUpTo (exhaustiveProgram steaneData) 1 :=
  exhaustiveProgram_corrects steaneData 1 (by rw [steane_distance]; decide)

example :
    IsStabilizerLabel steaneData (residualLabel (exhaustiveProgram steaneData)
      (Pi.single (0 : Fin 7) 1, 0)) := by
  apply exhaustiveProgram_corrects steaneData 1 (by rw [steane_distance]; decide)
  change pauliWeight (Pi.single (0 : Fin 7) 1) 0 ≤ 1
  decide

/-- Use a binary coset chart for the Steane code at its full logical dimension. -/
private noncomputable def steaneCoordinates :
    CosetCoordinates steaneData steaneData.encodedQubits steaneData.hX.rank :=
  Classical.choice (exists_cosetCoordinates steaneData)

/-- Select the finite channel basis of the Steane logical qubit. -/
private noncomputable def steaneLogicalIndex : Fin 2 ≃ Bits steaneData.encodedQubits :=
  (finCongr (by simp [steaneData_encodedQubits])).trans (Fintype.equivFin _).symm

example (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    let V := cssEmbedding (cosetEncodingMatrix steaneCoordinates steaneLogicalIndex)
    let E := cssIndexed (Pi.single (0 : Fin 7) 1, 0)
    tensorLeft (compiledRecovery steaneData)
      (tensorLeft (conjBranch E) (tensorLeft (conjBranch V) A)) =
        tensorLeft (conjBranch V) A := by
  apply compiledRecovery_corrects_pauli steaneData 1 (by rw [steane_distance]; decide)
  · exact fun j => cosetColumn_mem_codespace steaneCoordinates (steaneLogicalIndex j)
  · exact cosetEncodingMatrix_isometry steaneCoordinates steaneLogicalIndex
  · decide

end QatlibTests.CssCompiledRecoveryRegression
