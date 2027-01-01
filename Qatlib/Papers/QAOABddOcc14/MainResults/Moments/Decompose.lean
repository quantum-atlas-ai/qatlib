/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Characters

@[expose] public section

/-!
# Separate one coordinate without losing the multiplicity cap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators

variable {n l : ℕ} {ι : Type}

variable (i : Fin n) (S : Finset ι) (u : ι → Finset (Fin n)) (a : ι → ℝ) (w : ι → ℕ)

/-- The terms not involving the removed bit. -/
def omitBit := S.filter fun j => i ∉ u j

/-- Exactly those terms containing the removed bit. -/
def withBit := S.filter fun j => i ∈ u j

/-- The residual support after factoring the selected sign. -/
def rest (j : ι) := (u j).erase i

/-- Split the form into its constant and linear parts in the chosen bit. -/
theorem form_split (x : Basis n) :
    form S u a x = form (omitBit i S u) u a x +
      (bitSign x i : ℝ) * form (withBit i S u) (rest i u) a x := by
  rw [form,form,form,omitBit,withBit,Finset.mul_sum,add_comm]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => i ∈ u j) (fun j => a j * chi (u j) x)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [chi_extract (Finset.mem_filter.mp hj).2,rest,mul_left_comm]

/-- Splitting the form also decomposes the moment budget exactly. -/
theorem energy_split :
    energy l S u a w = energy l (omitBit i S u) u a w +
      weight l * energy l (withBit i S u) (rest i u) a w := by
  rw [energy,energy,energy,omitBit,withBit,Finset.mul_sum,add_comm]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => i ∈ u j)
    (fun j => (w j:ℝ) * (a j)^2 * (weight l)^(u j).card)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hm : i ∈ u j := (Finset.mem_filter.mp hj).2
  rw [show (u j).card = (rest i u j).card + 1 from (Finset.card_erase_add_one hm).symm,
    pow_succ]
  ring

/-- A surviving fiber in the constant part never grows. -/
theorem cap_omit (h : capped S u w) : capped (omitBit i S u) u w := by
  intro j hj
  refine (Finset.card_le_card ?_).trans (h j (Finset.mem_filter.mp hj).1)
  exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)

/-- All support sets in the linear part contain the removed bit, so
erasing that bit does not merge two previously different supports. -/
theorem cap_with (h : capped S u w) : capped (withBit i S u) (rest i u) w := by
  intro j hj
  obtain ⟨hS,hj⟩ := Finset.mem_filter.mp hj
  refine (Finset.card_le_card ?_).trans (h j hS)
  intro k hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hk
  obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp h₁
  refine Finset.mem_filter.mpr ⟨h₃,?_⟩
  simpa only [rest,Finset.insert_erase h₄,Finset.insert_erase hj] using
    congrArg (insert i) h₂

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
