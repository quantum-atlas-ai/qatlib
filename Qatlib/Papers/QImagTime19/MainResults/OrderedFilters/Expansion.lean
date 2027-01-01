/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterDeletion.Scale

@[expose] public section

/-!
# An ordered filter list with forced perturbations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.OrderedFilters

open Finset
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion

variable {ι M : Type} [DecidableEq ι] [NormedRing M]
  {V : ι → M → M} {γ : List ι} {P D U : Finset ι}
  {a : ι → Finset ι} {w : ι → ℝ} {i : ι} {φ : M → ℂ}

/-- In the backward order a forced index contributes only its
perturbation. Other available indices perform the actual step. -/
def run (V : ι → M → M) (P D : Finset ι) : List ι → M
  | [] => 1
  | j :: l =>
    let x := run V P D l
    if j ∈ P then V j x else if j ∈ D then x + V j x else x

theorem empty (V : ι → M → M) (γ : List ι) : run V ∅ ∅ γ = 1 := by
  induction γ with
  | nil => rfl
  | cons j l ih => simp [run,ih]

/-- Outside the actual chronological list the sets have no effect. -/
theorem agree {P' D' : Finset ι} (V : ι → M → M) (γ : List ι)
    (hp : ∀ i ∈ γ, i ∈ P ↔ i ∈ P') (hd : ∀ i ∈ γ, i ∈ D ↔ i ∈ D') :
    run V P D γ = run V P' D' γ := by
  induction γ with
  | nil => rfl
  | cons j l ih =>
    have eq := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      (fun i hi => hd i (List.mem_cons_of_mem _ hi))
    simp only [run,eq,hp j List.mem_cons_self,hd j List.mem_cons_self]

private theorem absent (hi : i ∉ γ) (V : ι → M → M) (P D : Finset ι) :
    run V P D γ = run V P (D.erase i) γ ∧
      run V P D γ = run V (insert i P) (D.erase i) γ := by
  have he : ∀ j ∈ γ, j ∈ D ↔ j ∈ D.erase i := by
    intro j hj
    have hn : j ≠ i := by rintro rfl; contradiction
    simp [hn]
  refine ⟨agree V γ (fun _ _ => Iff.rfl) he,agree V γ ?_ he⟩
  intro j hj
  have hn : j ≠ i := by rintro rfl; contradiction
  simp [hn]

/-- Expand exactly one filter in its own place in the sequence.
No commutation law is needed between neighboring operations. -/
theorem expand (hv : ∀ j x y, V j (x+y) = V j x + V j y)
    (hg : γ.Nodup) (hi : i ∈ γ) (hp : i ∉ P) (hd : i ∈ D) :
    run V P D γ = run V P (D.erase i) γ + run V (insert i P) (D.erase i) γ := by
  induction γ with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hg
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨h₀,h₁⟩ := absent hn V P D
      simp [run,hp,hd,←h₀,←h₁]
    · have he : j ≠ i := by rintro rfl; contradiction
      simp only [run,ih hl hi,mem_insert,mem_erase,ne_eq,he,false_or,not_false_eq_true,
        true_and,hv]
      split
      · rfl
      · split
        · exact add_add_add_comm _ _ _ _
        · rfl

end Qatlib.Papers.QImagTime19.MainResults.OrderedFilters
