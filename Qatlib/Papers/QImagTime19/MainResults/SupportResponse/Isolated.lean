/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportResponse.Bound
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Remove every available update outside a closed component
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportResponse

open Finset
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion
open Qatlib.Papers.QImagTime19.MainResults.SupportSeries

variable {ι : Type} [DecidableEq ι] {P Q D E B : Finset ι}
  {i : ι} {a : ι → Finset ι} {d : ℕ} {b : ℝ}
variable {U : Finset ι} {w : ι → ℝ} {X : Finset ι → Finset ι → ℂ}
variable {J : Type} [DecidableEq J] {S T : Finset J} {label : ι → J}

/-- The ratio does not change when only the portion reachable from
the forced tests is retained. Labels outside D need no separation. -/
theorem closed (hw : Weak U a w b) (hx : Laws U a w X)
    (hd : D ⊆ U) (hp : Disjoint P D) {I : Finset ι} (hi : P ⊆ I)
    (hc : ∀ j ∈ I, ∀ k ∈ D, k ∈ a j → k ∈ I) :
    X P D = X P (D ∩ I) := by
  induction D using Finset.strongInductionOn generalizing P with
  | _ D ih =>
    have hI : D ∩ I ⊆ D := inter_subset_left
    have hdI := hI.trans hd
    have hpI := Disjoint.mono_right hI hp
    by_cases ht : active a P D = ∅
    · have h0 : active a P (D ∩ I) = ∅ :=
        Subset.antisymm ((active_mono hI).trans ht.le) (empty_subset _)
      rw [hx.separate P D hd hp ht,hx.separate P _ hdI hpI h0]
    obtain ⟨i,hm⟩ := nonempty_iff_ne_empty.mpr ht
    obtain ⟨hj,hn⟩ := mem_inter.mp hm
    obtain ⟨j,hj',ha⟩ := mem_neighbors.mp hn
    have hu := hc j (hi hj') i hj ha
    have he := erase_ssubset hj
    have hd' := he.le.trans hd
    have hp' := Disjoint.mono_right he.le hp
    have hc' : ∀ j ∈ I, ∀ k ∈ D.erase i, k ∈ a j → k ∈ I :=
      fun j h k hk => hc j h k (he.le hk)
    have hs : Disjoint {i} (D.erase i) := disjoint_singleton_left.mpr (notMem_erase _ _)
    have heq : (D ∩ I).erase i = D.erase i ∩ I := by ext; simp
    have h₁ := ih _ he hd' hs (singleton_subset_iff.mpr hu) hc'
    have h₂ := ih _ he hd' hp' hi hc'
    have h₃ := ih _ he hd' (disjoint_insert_left.mpr ⟨notMem_erase _ _,hp'⟩)
      (insert_subset hu hi) hc'
    have hnz : 1 + X {i} (D.erase i) ≠ 0 := by
      have hh := denominator ((response hw hx hd' hs).trans (hw.single (hd hj) _))
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith only [hw.small]) hh)
    apply mul_right_cancel₀ hnz
    rw [hx.update _ _ _ hd hp hj,h₂,h₃,h₁,← heq,
      hx.update _ _ _ hdI hpI (mem_inter.mpr ⟨hj,hu⟩)]

end Qatlib.Papers.QImagTime19.MainResults.SupportResponse
