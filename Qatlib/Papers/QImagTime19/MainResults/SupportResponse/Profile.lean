/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportSeries.Step
public import Qatlib.Papers.QImagTime19.MainResults.FilterDeletion.Scale

@[expose] public section

/-!
# Switch all occurrences of a physical term with one label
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

/-- Keep exactly the positions whose physical labels are active. -/
def select (label : ι → J) (D : Finset ι) (S : Finset J) := D.filter fun i => label i ∈ S

/-- A switch indexed by physical terms leaves the temporal order intact. -/
def profile (label : ι → J) (X : Finset ι → Finset ι → ℂ)
    (P D : Finset ι) (S : Finset J) := X P (select label D S)

omit [DecidableEq ι] in
theorem chosen : i ∈ select label D S ↔ i ∈ D ∧ label i ∈ S := mem_filter

omit [DecidableEq ι] in
theorem subset (label : ι → J) (D : Finset ι) (S : Finset J) : select label D S ⊆ D :=
  filter_subset _ _

theorem update (hx : Laws U a w X) (hd : D ⊆ U) (hp : Disjoint P D) (hi : i ∈ D)
    (label : ι → J) :
    let t := term {label i} 1
    let E := D.erase i
    profile label X P D * (1 + t * profile label X {i} E) =
      profile label X P E + t * profile label X (insert i P) E := by
  intro t E
  funext S
  have h : select label E S = (select label D S).erase i := by
    ext j
    simp only [chosen,E,mem_erase,and_assoc]
  simp only [profile,Pi.mul_apply,Pi.add_apply,Pi.one_apply,h,t,term,singleton_subset_iff]
  by_cases he : label i ∈ S
  · simp only [he,ite_true,one_mul]
    exact hx.update P _ i ((subset label D S).trans hd)
      (Disjoint.mono_right (subset label D S) hp) (chosen.mpr ⟨hi,he⟩)
  have hn : i ∉ select label D S := fun h => he (chosen.mp h).2
  simp [he,erase_eq_of_notMem hn]

theorem inactive (hx : Laws U a w X) (hd : D ⊆ U) (hp : Disjoint P D)
    (ht : active a P D = ∅) (label : ι → J) :
    profile label X P D = fun _ => X P ∅ := by
  funext S
  have h := subset label D S
  exact hx.separate P _ (h.trans hd) (Disjoint.mono_right h hp)
    (Subset.antisymm ((active_mono (a := a) (P := P) h).trans ht.le) (empty_subset _))

end Qatlib.Papers.QImagTime19.MainResults.SupportResponse
