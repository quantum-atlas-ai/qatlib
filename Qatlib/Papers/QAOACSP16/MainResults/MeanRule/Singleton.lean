/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Large
import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Forcing exactly one active label at a site

Among the incident scopes take one of minimum cardinality. In each
other scope, pick one coordinate outside the marked scope and force
it to be greedy. This uses at most k+d mask bits at degree d.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open Greedy Dependence

variable {V : Type} [DecidableEq V] {m k : ℕ}
variable (R : Fin m → Finset V) (j : V)

/-- A cylinder of partitions in which j has one active label.
No relation between the other scopes is required. -/
theorem isolate (hw : ∀ i, (R i).card ≤ k) (hd : Function.Injective R)
    (hn : (atVertex R j).Nonempty) :
    ∃ (i : Fin m) (B : Finset V) (y : V → Bool), j ∈ R i ∧
      B.card ≤ k + (atVertex R j).card ∧ ∀ r, matchOn B y r → active R r j = {i} := by
  obtain ⟨i,hi,hmin⟩ := (atVertex R j).exists_min_image (fun i => (R i).card) hn
  have hij := (Finset.mem_filter.mp hi).2
  let A := (atVertex R j).erase i
  have hwit (t : Fin m) : ∃ v : V, t ∈ A → v ∈ R t ∧ v ∉ R i := by
    by_cases ht : t ∈ A
    · obtain ⟨hne,hin⟩ := Finset.mem_erase.mp ht
      have hns : ¬ R t ⊆ R i :=
        fun h => hne (hd (Finset.eq_of_subset_of_card_le h (hmin t hin)))
      obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hns
      exact ⟨v,fun _ => ⟨hv,hv'⟩⟩
    exact ⟨j,fun h => (ht h).elim⟩
  choose w h using hwit
  let B := R i ∪ A.image w
  let y (v : V) := decide (v = j ∨ v ∉ R i)
  have hB : B.card ≤ k + (atVertex R j).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hw i)
      (Finset.card_image_le.trans (Finset.card_le_card (Finset.erase_subset _ _))))
  refine ⟨i,B,y,hij,hB,fun r hr => ?_⟩
  have ha : i ∈ active R r j := by
    refine Finset.mem_filter.mpr ⟨hi,fun v hv => ?_⟩
    rw [hr v (Finset.mem_union_left _ hv)]
    simp [y,hv]
  ext t
  rw [Finset.mem_singleton]
  refine ⟨fun ht => ?_,by rintro rfl; exact ha⟩
  by_contra he
  have hh : t ∈ A := Finset.mem_erase.mpr ⟨he,(Finset.mem_filter.mp ht).1⟩
  obtain ⟨hw₁,hw₂⟩ := h t hh
  have hw₃ : w t ≠ j := by rintro hw'; exact hw₂ (hw' ▸ hij)
  have hc := active_bit R ht hw₁
  rw [hr _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh))] at hc
  simp [y,hw₂,hw₃] at hc

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
