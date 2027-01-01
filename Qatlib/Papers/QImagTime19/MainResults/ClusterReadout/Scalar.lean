/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterReadout.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Dimension-free acquisition of expectations by connected physical subsets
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

/-- Any finite prefix, any contraction on an arbitrary q-site region,
any physical incidence structure. No decomposition of space is used. -/
theorem scalar (hn : 0 < n) (hk : 0 < k) (hr : 0 < r)
    (ht : 192*k*r*|β| ≤ 1) (hF : Incidence F r) (hL : L ≤ n*m)
    (hf : ∀ i, (F i).card ≤ k) (hs : ∀ i, Supported (F i) (H i))
    (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (ha : Supported S A) (hA : ‖A‖ ≤ 1) (hq : S.card ≤ q) (l : ℕ) :
    ‖mean (trotterSeq H (β/n) ψ L) A -
      ∑ B ∈ clusters F S q k r l,
        coeff (fun R => mean (trotterSeq (restrict H R) (β/n) ψ L) A) B‖ ≤ 1 / 2^l := by
  have hv := CutContraction.schedule_load hF hL
  have hc : ∀ i, ((schedule F L) i).card ≤ k := fun i => hf (index m i.val)
  have ho := FilterWindow.term_degree hv hc S
  have hm := (FilterWindow.root_degree hv hk S).trans (Nat.mul_le_mul_left _ hq)
  have h := FilterWindow.physical_time hn ht
  have hu : 0 < k*(n*r) := by positivity
  have hw : 32*(k*(n*r):ℕ)*(6*|β/n|) ≤ 1 := by linarith only [h]
  have ht' : |β/n| ≤ 1/2 := by
    have hh : 1 ≤ ((k*(n*r):ℕ):ℝ) := by exact_mod_cast hu
    linarith only [h,mul_le_mul_of_nonneg_right hh (abs_nonneg (β/n))]
  have hn' : Weak (updates L) (overlap (supports S (schedule F L)) (updates L))
      (FilterWord.size (β/n)) (6*|β/n|) := by
    apply FilterDeletion.weak_of_degree hu (by positivity) hw _ (FilterWord.nonneg _)
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact le_rfl
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact ho j
  have hx := FilterWord.laws_of_filters (H:=terms H L) (s:=schedule F L)
    (fun i => hs (index m i.val)) ha (fun i => hH (index m i.val)) hA ht' hψ hp
  have hh := SupportResponse.accuracy hn' hx (Subset.refl _) (not_update L)
    (root_edge F S) (within_edge F S) (show FilterWord.size (L:=L) (β/n) none ≤ 1 from le_rfl)
    hm hw (clusters F S q k r l) (l := l) (fun _ => SupportSearch.cluster_cover hF hq hf)
  rw [FilterWord.readout _ _ _ hψ (Subset.refl _),FilterWord.keep_all,path_eq,
    profile_eq _ _ _ hψ] at hh
  exact hh

end Qatlib.Papers.QImagTime19.MainResults.ClusterReadout
