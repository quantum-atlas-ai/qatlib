/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowWork.Count

@[expose] public section

/-!
# Computing a complete local Pauli table with one shared trajectory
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

/-- Form a table of all measured moments. One trajectory and one
normalization denominator are shared by the whole table. -/
def table (a : Fin N → State Bool) (K : Filters F) (L : ℕ) (h : S ⊆ T) :
    Run (Label S → ℂ) :=
  (iterate T a K L).bind fun x =>
    (quadratic 1 x).bind fun z =>
      (DenseInputs.words S).bind fun P =>
        tabulate fun u => (quadratic (place h (P u)) x).bind fun y => ⟨y/z,11⟩

theorem table_value (ha : ∀ i, ‖a i‖ = 1) (A : Filters F) (τ : ℝ) (L : ℕ) (h : S ⊆ T) :
    (table a (filterTable A τ) L h).value =
      moments S (marginal S (trotterSeq (FilterWindow.restrict F T (embedded A))
        τ (tensor a) L)) := by
  funext u
  simp only [table,Run.bind,tabulate,iterate_value,DenseInputs.words_value,quadratic_value]
  have hh := WindowData.moment ha A τ L h u
  simp only [pairSum_eq] at hh
  exact hh

def quadraticCost (t : ℕ) := 8*(2^t)^2 + 9*2^t

def wordCost (q : ℕ) := 4^q * (2^q * (2^q * (6*q)))

/-- Termwise arithmetic with one complex division per measured label.
The small matrix exponentials are supplied separately. -/
def tableCost (t q n r : ℕ) :=
  vectorCost t n r + (quadraticCost t + (wordCost q + 4^q*(quadraticCost t+11)))

theorem table_work (he : ∀ i, (F i).Nonempty) (hr : Incidence F r) (hL : L ≤ n*m)
    (a : Fin N → State Bool) (K : Filters F) (h : S ⊆ T) :
    (table a K L h).work ≤ tableCost T.card S.card n r := by
  simp only [table,Run.bind,quadratic_work,DenseInputs.words_work,tabulate,count,
    sum_const,card_univ,entries,smul_eq_mul,tableCost,wordCost,quadraticCost]
  exact Nat.add_le_add_right (iterate_le he hr hL _ _ _) _

end Qatlib.Papers.QImagTime19.MainResults.WindowWork
