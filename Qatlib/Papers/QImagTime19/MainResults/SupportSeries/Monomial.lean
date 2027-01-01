/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportSeries.Coefficient

@[expose] public section

/-!
# Support monomials and the finite Boolean expansion
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportSeries

open Finset

variable {J : Type} [DecidableEq J] {S T : Finset J} {i : J}
  {f g : Finset J → ℂ}

/-- One contribution with prescribed support. -/
def term (S : Finset J) (z : ℂ) (B : Finset J) : ℂ := if S ⊆ B then z else 0

theorem term_mul (S T : Finset J) (z u : ℂ) :
    term S z * term T u = term (S ∪ T) (z*u) := by
  funext B
  simp only [Pi.mul_apply,term,union_subset_iff]
  split_ifs <;> simp_all

theorem coeff_term (S T : Finset J) (z : ℂ) :
    coeff (term S z) T = if T = S then z else 0 := by
  by_cases h : T = S
  · subst T
    rw [ite_eq_left rfl,coeff,sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl _))]
    · simp [sign,term,← two_mul,pow_mul]
    · intro B hb he
      have hn : ¬ S ⊆ B := fun hs => he (Subset.antisymm (mem_powerset.mp hb) hs)
      simp [term,hn]
  rw [ite_eq_right h]
  by_cases hu : T ⊆ S
  · have hn : ¬ S ⊆ T := fun hs => h (Subset.antisymm hu hs)
    exact sum_eq_zero fun B hb => by
      have hh : ¬ S ⊆ B := fun hs => hn (hs.trans (mem_powerset.mp hb))
      simp [term,hh]
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hu
  apply ignored _ hi
  intro B _
  have hh : S ⊆ insert i B ↔ S ⊆ B := by
    refine ⟨fun hs j hj => ?_,fun hs => hs.trans (subset_insert _ _)⟩
    exact (mem_insert.mp (hs hj)).resolve_left (fun he => hi' (he ▸ hj))
  simp only [term,hh]

variable [Fintype J]

theorem expand (f : Finset J → ℂ) : f = ∑ S : Finset J, term S (coeff f S) := by
  funext B
  rw [Finset.sum_apply]
  simp only [term,← sum_filter]
  have he : (univ.filter (fun S : Finset J => S ⊆ B)) = B.powerset := by ext; simp
  rw [he,recover]

end Qatlib.Papers.QImagTime19.MainResults.SupportSeries
