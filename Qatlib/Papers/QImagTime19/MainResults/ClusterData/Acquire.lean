/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterData.Cost

@[expose] public section

/-!
# Cost and trace error for the same small-support acquisition program
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterData

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.SupportSearch (clusters depth)
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork (matrix matrixCost)

variable {N m n k r q l L : ℕ} {S T : Finset (Fin N)}
  {F : Fin m → Finset (Fin N)} {B : Finset (Fin m)}
  {a : Fin N → State Bool} {τ β : ℝ} {A : Filters F}

variable [NeZero m]

/-- The estimator uses known small filter blocks, pure one-site inputs and
finite arithmetic. Neither a spatial dimension nor a spatial ordering of
the sites is needed. Chronological ordering of the terms is preserved. -/
theorem accuracy (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1)
    (hF : Incidence F r) (hL : L ≤ n*m) (he : ∀ i, (F i).Nonempty)
    (hf : ∀ i, (F i).card ≤ k) (hA : ∀ i, ‖A i‖ ≤ 1) (ha : ∀ i, ‖a i‖ = 1)
    (hq : S.card ≤ q) (l : ℕ) :
    let out := acquire S q k r l a (filterTable A (β/n)) L
    out.work ≤ cost q k l n r ∧
    (clusters F S q k r l).card ≤ 2^depth q k r l ∧
    (∀ B ∈ clusters F S q k r l, ∀ T ∈ B.powerset, (sites F S T).card ≤ q+(q+l)*k) ∧
    traceDist out.value (marginal S (trotterSeq (embedded A) (β/n) (tensor a) L)) ≤ 1 / 2^l := by
  intro out
  refine ⟨work he hF hf hL hq a _ l,SupportSearch.cluster_count _ _ _ _ _ _,?_,?_⟩
  · intro B hB T hT
    exact region hf hq ((card_le_card (mem_powerset.mp hT)).trans
      (SupportSearch.cluster_size hB))
  · have hp : ProductClustering.Product (tensor a) := ⟨fun i => amp (a i),fun _ => rfl⟩
    unfold out
    rw [acquire_value _ _ _ _ _ ha]
    exact ClusterReadout.trace_error hn hk hr ht hF hL hf (embedded_support A)
      (embedded_norm hA) (tensor_unit ha) hp hq l

end Qatlib.Papers.QImagTime19.MainResults.ClusterData
