/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowWork.Iterate

@[expose] public section

/-!
# Prefix cost via site incidence instead of the total number of terms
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

open Qatlib.Papers.QImagTime19.MainResults.CutContraction (schedule touches schedule_load)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)

/-- Every nonempty term kept inside T consumes at least one of the
visits to a site in T. This applies to partial final sweeps. -/
theorem retained_le (he : ∀ i, (F i).Nonempty) (hr : Incidence F r)
    (hL : L ≤ n*m) (T : Finset (Fin N)) :
    retained F T L ≤ T.card*(n*r) := by
  let J := (univ : Finset (Fin L)).filter fun i => F (index m i.val) ⊆ T
  have hj : retained F T L = J.card := by rw [retained]; exact (card_filter _ _).symm
  have hh : J ⊆ T.biUnion (touches (schedule F L)) := by
    intro i hi
    obtain ⟨x,hx⟩ := he (index m i.val)
    exact mem_biUnion.mpr ⟨x,(mem_filter.mp hi).2 hx,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  rw [hj]
  calc
    _ ≤ _ := card_le_card hh
    _ ≤ ∑ x ∈ T, (touches (schedule F L) x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ T, n*r := sum_le_sum fun x _ => schedule_load hr hL x
    _ = _ := by simp

/-- The local register has t qubits. Only n times r visits per site
can incur the dense update cost. -/
def vectorCost (t n r : ℕ) := 2^t*(6*t) + t*(n*r)*(8*(2^t)^2)

theorem iterate_le (he : ∀ i, (F i).Nonempty) (hr : Incidence F r) (hL : L ≤ n*m)
    (T : Finset (Fin N)) (a : Fin N → State Bool) (K : Filters F) :
    (iterate T a K L).work ≤ vectorCost T.card n r := by
  rw [iterate_work,vectorCost]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (retained_le he hr hL T)) _

end Qatlib.Papers.QImagTime19.MainResults.WindowWork
