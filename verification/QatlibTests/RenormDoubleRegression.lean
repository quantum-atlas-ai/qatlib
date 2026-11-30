/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RenormAlg04.MainResults.DoubleLayer

@[expose] public section


/-!
# Complex orientation and virtual-bond regressions

The unnormalized ket `(1,i)` and the Hermitian Pauli Y observable give
expectation `2`; the literal ket-first Eq. (3) gives `-2`. A two-site
entangled ket tests the independent virtual sums and product observable.
The one-cell grid uses virtual dimension three to catch spurious boundary
summations, which are absent from the canonical open-grid amplitude.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Qatlib.Papers.RenormAlg04.MainResults

namespace QatlibTests.RenormDouble

/-- The non-real two-component ket used to expose a transpose error. -/
def ket (s : Fin 2) : ℂ := if s = 0 then 1 else Complex.I

/-- Pauli Y has imaginary off-diagonal entries in the standard row convention. -/
def pauliY (s t : Fin 2) : ℂ :=
  if s = 0 then (if t = 0 then 0 else -Complex.I)
  else (if t = 0 then Complex.I else 0)

/-- A one-site tensor with one trivial virtual assignment. -/
def oneTensor (_ : Fin 1) (s : Fin 2) (_ : Fin 1) : ℂ := ket s

/-- A singleton virtual configuration has the unique leg at its only site. -/
def oneLeg (_ : Fin 1) (_ : Fin 1) : Fin 1 := 0

/-- The test observable is Hermitian, so the discrepancy is not a nonobservable artifact. -/
theorem y_hermitian : Matrix.conjTranspose (pauliY : Matrix (Fin 2) (Fin 2) ℂ) = pauliY := by
  ext s t
  change star (pauliY t s) = pauliY s t
  fin_cases s <;> fin_cases t <;> simp [pauliY]

/-- Correct bra-first contraction gives the positive Pauli Y expectation. -/
theorem complex_value :
    netContract (doubleSite oneTensor (fun _ => pauliY)) oneLeg = 2 := by
  norm_num [netContract, doubleSite, oneTensor, oneLeg, ket, pauliY,
    Fin.sum_univ_succ, Fin.prod_univ_succ]

/-- The standard matrix expectation has the same positive value. -/
theorem actual_value :
    dotProduct (star (netAmp oneTensor oneLeg))
      ((productObs (fun _ : Fin 1 => pauliY)).mulVec (netAmp oneTensor oneLeg)) = 2 := by
  rw [← expContract]
  exact complex_value

/-- The printed ket-first order instead gives the negative value on the same ket. -/
theorem printed_value :
    netContract (fun p l r => ∑ s : Fin 2, ∑ t : Fin 2,
      pauliY s t * oneTensor p s l * star (oneTensor p t r)) oneLeg = -2 := by
  norm_num [netContract, oneTensor, oneLeg, ket, pauliY,
    Fin.sum_univ_succ, Fin.prod_univ_succ]

/-- The printed unrestricted identity fails for a genuine complex Hermitian example. -/
theorem printed_gap :
    netContract (fun p l r => ∑ s : Fin 2, ∑ t : Fin 2,
      pauliY s t * oneTensor p s l * star (oneTensor p t r)) oneLeg ≠
      dotProduct (star (netAmp oneTensor oneLeg))
        ((productObs (fun _ : Fin 1 => pauliY)).mulVec (netAmp oneTensor oneLeg)) := by
  rw [printed_value, actual_value]
  norm_num

/-- A shared dimension-two bond produces the entangled ket `|00> + i|11>`. -/
def bellTensor (p s b : Fin 2) : ℂ :=
  if s = b then (if p = 0 then 1 else ket s) else 0

/-- Both sites read the same genuine internal virtual bond. -/
def bellLeg (b : Fin 2) (_ : Fin 2) : Fin 2 := b

/-- The left observable is Pauli X and the right one is Pauli Y. -/
def bellObs (p s t : Fin 2) : ℂ :=
  if p = 0 then (if s = t then 0 else 1) else pauliY s t

/-- Independent bra/ket bond sums reproduce the entangled product expectation. -/
theorem entangled_value :
    netContract (doubleSite bellTensor bellObs) bellLeg = 2 := by
  norm_num [netContract, doubleSite, bellTensor, bellLeg, bellObs, ket, pauliY,
    Fin.sum_univ_succ, Fin.prod_univ_succ]

/-- A dimension-three one-cell tensor ignores its four absent boundary bonds. -/
def cellTensor : Qatlib.Concepts.PepsTransfer.OpenGridPeps.Tensor 1 1 2 3 :=
  fun _ _ s _ _ _ _ => ket s

/-- No artificial factor of the virtual dimension occurs at an open one-cell boundary. -/
theorem cell_amplitude (s : Fin 2) :
    netAmp (gridTensor cellTensor) (gridLegs (by decide : 0 < 3)) (fun _ => s) = ket s := by
  rw [gridAmp]
  simp [Qatlib.Concepts.PepsTransfer.OpenGridPeps.amplitude,
    Qatlib.Concepts.PepsTransfer.OpenGridPeps.value, cellTensor]

end QatlibTests.RenormDouble
