/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterData.Sum
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Product-state acquisition cost at bounded physical incidence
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

/-- Price for the alternating sum at one support. -/
def differenceCost (q k l n r : ℕ) :=
  2^(q+l) * (matrixCost (q+(q+l)*k) q n r + 8*(2^q)^2)

/-- Complete scalar cost for an input table, after providing the local
exponential blocks. Label decisions and indexing are separate. -/
def cost (q k l n r : ℕ) :=
  2^depth q k r l * (differenceCost q k l n r + 8*(2^q)^2)

theorem part_work (he : ∀ i, (F i).Nonempty) (hF : Incidence F r) (hf : ∀ i, (F i).card ≤ k)
    (hL : L ≤ n*m) (hq : S.card ≤ q) (a : Fin N → State Bool) (K : Filters F)
    (hb : B.card ≤ q+l) :
    (part S a K L B).work ≤ matrixCost (q+(q+l)*k) q n r :=
  (WindowWork.matrix_work he hF hL a (mask K B) (observed F S B)).trans
    (WindowWork.matrix_mono (region hf hq hb) hq _ _)

theorem difference_work (he : ∀ i, (F i).Nonempty) (hF : Incidence F r) (hf : ∀ i, (F i).card ≤ k)
    (hL : L ≤ n*m) (hq : S.card ≤ q) (a : Fin N → State Bool) (K : Filters F)
    (hb : B.card ≤ q+l) :
    (difference S a K L B).work ≤ differenceCost q k l n r := by
  refine (combine_work (SupportSeries.sign B) (part S a K L) (R := B.powerset) (fun T hT =>
    part_work he hF hf hL hq a K ((card_le_card (mem_powerset.mp hT)).trans hb))).trans ?_
  rw [card_powerset,WindowWork.count,differenceCost]
  gcongr

theorem work (he : ∀ i, (F i).Nonempty) (hF : Incidence F r) (hf : ∀ i, (F i).card ≤ k)
    (hL : L ≤ n*m) (hq : S.card ≤ q) (a : Fin N → State Bool) (K : Filters F) (l : ℕ) :
    (acquire S q k r l a K L).work ≤ cost q k l n r := by
  refine (combine_work (fun _ => 1) (difference S a K L) (R := clusters F S q k r l) (fun B hB =>
    difference_work he hF hf hL hq a K (SupportSearch.cluster_size hB))).trans ?_
  rw [WindowWork.count,cost]
  have h := SupportSearch.cluster_count F S q k r l
  gcongr

end Qatlib.Papers.QImagTime19.MainResults.ClusterData
