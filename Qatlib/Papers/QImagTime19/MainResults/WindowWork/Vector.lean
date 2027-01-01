/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowData.Initial
public import Qatlib.Papers.QImagTime19.MainResults.Resource.DenseInputs
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counted state-vector propagation and complex quadratic forms
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowWork

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters endpoint endpoint_zero endpoint_succ pairSum pairSum_eq
   embedded filterTable embedded_filter sequence normalized_readout tensor_unit)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor tensor_amp)
open Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable
  (Label test moments on_state)

open Resource.DenseElimination
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space place seed transitions)

variable {N d m n k r w L v : ℕ} {S T : Finset (Fin N)}
    {F : Fin m → Finset (Fin N)} {a : Fin N → State Bool} {τ β : ℝ}
    {p : Fin N ↪ (Fin d → ℤ)}

variable {I : Type} [Fintype I]

/-- One complex multiplication and addition per matrix entry. -/
def applyMatrix (M : Matrix I I ℂ) (x : I → ℂ) : Run (I → ℂ) :=
  tabulate fun i => AssembleFit.accumulate fun j => AssembleFit.mul (M i j) (x j)

theorem apply_value (M : Matrix I I ℂ) (x : I → ℂ) (i : I) :
    (applyMatrix M x).value i = ∑ j, M i j * x j := rfl

theorem apply_work (M : Matrix I I ℂ) (x : I → ℂ) :
    (applyMatrix M x).work = 8*Fintype.card I^2 := by
  simp [applyMatrix,AssembleFit.accumulate,AssembleFit.mul,tabulate,Run.bind]
  ring

/-- Evaluate the matrix-vector product before taking the inner product.
Each conjugation adds one sign change to the real arithmetic charge. -/
def quadratic (M : Matrix I I ℂ) (x : I → ℂ) : Run ℂ :=
  (applyMatrix M x).bind fun y =>
    AssembleFit.accumulate fun i => ⟨conj (x i) * y i,7⟩

theorem quadratic_value (M : Matrix I I ℂ) (x : I → ℂ) :
    (quadratic M x).value = ∑ i, conj (x i) * ∑ j, M i j * x j := rfl

theorem quadratic_work (M : Matrix I I ℂ) (x : I → ℂ) :
    (quadratic M x).work = 8*Fintype.card I^2+9*Fintype.card I := by
  simp only [quadratic,Run.bind,apply_work,AssembleFit.accumulate,tabulate]
  simp
  all_goals ring

/-- Build one local state array from the given single-qubit data. -/
def start (T : Finset (Fin N)) (a : Fin N → State Bool) : Run (Space T → ℂ) :=
  tabulate fun x => ⟨seed T a x,6*T.card⟩

theorem start_value (T : Finset (Fin N)) (a : Fin N → State Bool) :
    (start T a).value = seed T a := rfl

theorem count (T : Finset (Fin N)) : Fintype.card (Space T) = 2^T.card := by
  simp [Space]

theorem start_work (T : Finset (Fin N)) (a : Fin N → State Bool) :
    (start T a).work = 2^T.card * (6*T.card) := by simp [start,tabulate]

end Qatlib.Papers.QImagTime19.MainResults.WindowWork
