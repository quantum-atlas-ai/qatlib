/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportSearch.Terms

@[expose] public section

/-!
# Active physical term labels on a chronological Trotter prefix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterReadout

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Weak)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op mean overlap)
open Qatlib.Papers.QImagTime19.MainResults.FilterWord
  (supports updates perturb order path keep not_update)
open Qatlib.Papers.QImagTime19.MainResults.FilterWindow (terms path_eq)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (schedule)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.SupportResponse (select profile)
open Qatlib.Papers.QImagTime19.MainResults.SupportSearch (clusters touching links)
open Qatlib.Papers.QImagTime19.MainResults.SupportSeries (coeff)

variable {N m n k r q l L : ℕ} {S T : Finset (Fin N)}
  {F : Fin m → Finset (Fin N)} {B : Finset (Fin m)}
  {A : Op N} {ψ : State (Bits N)} {τ β : ℝ} {H : Fin m → Op N}

variable [NeZero m]

/-- The distinguished test has no update. Its dummy index is never consulted. -/
def label (m : ℕ) [NeZero m] : Option (Fin L) → Fin m
  | none => index m 0
  | some i => index m i.val

/-- Omit complete terms across all their occurrences without reordering. -/
def restrict (H : Fin m → Op N) (B : Finset (Fin m)) (j : Fin m) :=
  if j ∈ B then H j else 0

theorem selected (H : Fin m → Op N) (L : ℕ) (B : Finset (Fin m)) :
    keep (terms H L) (select (label m) (updates L) B) = terms (restrict H B) L := by
  funext i
  simp only [keep,SupportResponse.chosen,FilterWord.mem_update,true_and]
  rfl

theorem profile_eq (H : Fin m → Op N) (τ : ℝ) (A : Op N) (hψ : ‖ψ‖ = 1) (L : ℕ) :
    let X := OrderedFilters.ratio (perturb (terms H L) τ A) (mean ψ) (order (List.finRange L))
    profile (label m) X {none} (updates L) =
      fun B => mean (trotterSeq (restrict H B) τ ψ L) A := by
  intro X
  funext B
  rw [profile]
  unfold X
  rw [FilterWord.readout _ _ _ hψ (SupportResponse.subset _ _ _),selected,path_eq]

theorem root_edge (F : Fin m → Finset (Fin N)) (S : Finset (Fin N)) (j : Option (Fin L))
    (hj : j ∈ updates L) (he : j ∈ overlap (supports S (schedule F L)) (updates L) none) :
    label m j ∈ touching F S := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  exact SupportSearch.edge (mem_filter.mp he).2

theorem within_edge (F : Fin m → Finset (Fin N)) (S : Finset (Fin N)) (j : Option (Fin L))
    (hj : j ∈ updates L) (i : Option (Fin L)) (hi : i ∈ updates L)
    (he : i ∈ overlap (supports S (schedule F L)) (updates L) j) :
    label m i ∈ links F (label m j) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact SupportSearch.edge (mem_filter.mp he).2

end Qatlib.Papers.QImagTime19.MainResults.ClusterReadout
