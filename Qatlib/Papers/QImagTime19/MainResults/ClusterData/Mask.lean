/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterReadout.Trace
public import Qatlib.Papers.QImagTime19.MainResults.WindowWork.Acquire

@[expose] public section

/-!
# Small registers and exponential blocks for a physical cluster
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

/-- Keep precisely the observed sites and all sites in the selected terms. -/
def sites (F : Fin m → Finset (Fin N)) (S : Finset (Fin N)) (B : Finset (Fin m)) :=
  S ∪ B.biUnion F

theorem observed (F : Fin m → Finset (Fin N)) (S : Finset (Fin N))
    (B : Finset (Fin m)) : S ⊆ sites F S B := subset_union_left

theorem region (hf : ∀ i, (F i).card ≤ k) (hq : S.card ≤ q) (hb : B.card ≤ q+l) :
    (sites F S B).card ≤ q + (q+l)*k := by
  refine (card_union_le _ _).trans (Nat.add_le_add hq ?_)
  calc
    _ ≤ ∑ i ∈ B, (F i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ B, k := sum_le_sum fun _ _ => hf _
    _ = B.card*k := by simp
    _ ≤ (q+l)*k := Nat.mul_le_mul_right _ hb

/-- Set the inactive Hamiltonians to zero. -/
def selected (A : Filters F) (B : Finset (Fin m)) : Filters F :=
  fun i => if i ∈ B then A i else 0

/-- The corresponding filter table reuses the supplied blocks and the
identity. No selected subset requires a fresh matrix exponential. -/
def mask (K : Filters F) (B : Finset (Fin m)) : Filters F :=
  fun i => if i ∈ B then K i else 1

theorem mask_eq (A : Filters F) (τ : ℝ) (B : Finset (Fin m)) :
    mask (filterTable A τ) B = filterTable (selected A B) τ := by
  funext i
  by_cases hi : i ∈ B
  · simp [mask,selected,filterTable,hi]
  simp [mask,selected,filterTable,hi,FilterScale.filterOp]

theorem embedded_eq (A : Filters F) (S : Finset (Fin N)) (B : Finset (Fin m)) :
    FilterWindow.restrict F (sites F S B) (embedded (selected A B)) =
      ClusterReadout.restrict (embedded A) B := by
  funext i
  by_cases hi : i ∈ B
  · have hs : F i ⊆ sites F S B :=
      fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hx⟩)
    simp [FilterWindow.restrict,ClusterReadout.restrict,hs,hi,embedded,selected]
  have h0 : lift (splitSites (F i)) 0 = 0 := by ext; simp [lift]
  simp [FilterWindow.restrict,ClusterReadout.restrict,hi,embedded,selected,h0]

end Qatlib.Papers.QImagTime19.MainResults.ClusterData
