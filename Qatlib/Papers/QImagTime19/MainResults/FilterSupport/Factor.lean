/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterSupport.Local

@[expose] public section

/-!
# Separation of the ordered perturbation and the retained filters
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterSupport

open Matrix Finset LocalSupport LocalFilter
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Laws active neighbors)
open Qatlib.Papers.QImagTime19.MainResults.OrderedFilters (run ratio)

variable {ι : Type} [DecidableEq ι] {N : ℕ} {S T : Finset (Fin N)}
  {P D U : Finset ι} {γ : List ι} {s : ι → Finset (Fin N)}
  {ψ : State (Bits N)}
variable {V : ι → Op N → Op N} {i : ι}

/-- The physical wires touched by the indicated labels. -/
def wires (s : ι → Finset (Fin N)) (P : Finset ι) := P.biUnion s

/-- Neighboring updates are determined by intersection of the actual
supports. The list of permitted updates need not contain the root. -/
def overlap (s : ι → Finset (Fin N)) (U : Finset ι) (i : ι) :=
  U.filter (fun j => ¬Disjoint (s i) (s j))

omit [DecidableEq ι] in
theorem subset_wires (s : ι → Finset (Fin N)) (h : i ∈ P) : s i ⊆ wires s P :=
  fun _ hx => mem_biUnion.mpr ⟨i,h,hx⟩

theorem disjoint_wires (hd : D ⊆ U) (he : active (overlap s U) P D = ∅) :
    Disjoint (wires s P) (wires s D) := by
  refine disjoint_left.mpr ?_
  intro x hp ha
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hp
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp ha
  have h : j ∈ active (overlap s U) P D := mem_inter.mpr
    ⟨hj,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hd hj,fun h => disjoint_left.mp h hx hy⟩⟩⟩
  exact notMem_empty j (he ▸ h)

theorem run_support (hv : ∀ i, Local (s i) (V i)) (hp : ∀ i ∈ P, s i ⊆ S)
    (hd : ∀ i ∈ D, s i ⊆ S) (γ : List ι) : Supported S (run V P D γ) := by
  induction γ with
  | nil => exact identity _
  | cons i l ih =>
    rw [run]
    split
    next hi => exact (hv i).closed S (hp i hi) _ ih
    split
    next hi => exact add ih ((hv i).closed S (hd i hi) _ ih)
    exact ih

/-- The relative order of all operations in either component is
unchanged. This factorization is only across disjoint components. -/
theorem factor (hv : ∀ i, Local (s i) (V i)) (h : Disjoint P D)
    (hp : ∀ i ∈ P, s i ⊆ S) (hd : ∀ i ∈ D, s i ⊆ T)
    (hst : Disjoint S T) (γ : List ι) :
    run V P D γ = run V P ∅ γ * run V ∅ D γ := by
  induction γ with
  | nil => simp [run]
  | cons i l ih =>
    by_cases hi : i ∈ P
    · have hj : i ∉ D := disjoint_left.mp h hi
      simp only [run,ih,hi,hj,notMem_empty,ite_true,ite_false]
      exact (hv i).last T (Disjoint.mono_left (hp i hi) hst) _ _
        (run_support hv (by simp) hd l)
    by_cases hj : i ∈ D
    · simp only [run,ih,hi,hj,notMem_empty,ite_true,ite_false]
      rw [(hv i).first S (Disjoint.mono_left (hd i hj) hst.symm) _ _
        (run_support hv hp (by simp) l),Matrix.mul_add]
    simp only [run,ih,hi,hj,notMem_empty,ite_false]

end Qatlib.Papers.QImagTime19.MainResults.FilterSupport
