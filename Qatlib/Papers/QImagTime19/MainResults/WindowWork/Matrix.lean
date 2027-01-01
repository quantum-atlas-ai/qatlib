/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowWork.Table
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A charged reconstruction of the window marginal at every prefix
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

variable [NeZero m]

open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable (entries recovery)

/-- Prepare a full output matrix. Rebuilding the Pauli matrix array
for the final synthesis is charged even when stored values could be reused. -/
def matrix (a : Fin N → State Bool) (K : Filters F) (L : ℕ) (h : S ⊆ T) :
    Run (Matrix (Space S) (Space S) ℂ) :=
  (table a K L h).bind fun z =>
    (DenseInputs.words S).bind fun P => DenseInputs.read S P z

theorem matrix_value (ha : ∀ i, ‖a i‖ = 1) (A : Filters F) (τ : ℝ) (L : ℕ) (h : S ⊆ T) :
    (matrix a (filterTable A τ) L h).value =
      marginal S (trotterSeq (FilterWindow.restrict F T (embedded A)) τ (tensor a) L) := by
  simp only [matrix,Run.bind,DenseInputs.words_value,table_value ha,DenseInputs.read_value,recovery]

/-- Complete input-to-matrix cost after evaluating the filter entries. -/
def matrixCost (t q n r : ℕ) :=
  tableCost t q n r + (wordCost q +
    (q + (4^q*6 + 2^q * (2^q * (8 * 4^q)))))

theorem matrix_work (he : ∀ i, (F i).Nonempty) (hr : Incidence F r) (hL : L ≤ n*m)
    (a : Fin N → State Bool) (K : Filters F) (h : S ⊆ T) :
    (matrix a K L h).work ≤ matrixCost T.card S.card n r := by
  simp only [matrix,Run.bind,DenseInputs.words_work,DenseInputs.read_work,matrixCost,wordCost]
  exact Nat.add_le_add_right (table_work he hr hL _ _ _) _

omit [NeZero m] in
theorem matrix_mono {x y q t : ℕ} (hx : x ≤ t) (hy : y ≤ q) (n r : ℕ) :
    matrixCost x y n r ≤ matrixCost t q n r := by
  unfold matrixCost tableCost vectorCost quadraticCost wordCost
  gcongr

omit [NeZero m] in
theorem table_mono {x y q t : ℕ} (hx : x ≤ t) (hy : y ≤ q) (n r : ℕ) :
    tableCost x y n r ≤ tableCost t q n r := by
  unfold tableCost vectorCost quadraticCost wordCost
  gcongr

end Qatlib.Papers.QImagTime19.MainResults.WindowWork
