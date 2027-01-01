/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Grid

@[expose] public section

/-!
# Exact degrees of the marked and auxiliary sites

A used auxiliary site is incident to precisely one label for each
possible value of the forgotten center coordinate. The construction
does not require counting the full auxiliary address space.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

open Dependence

variable {h s d m : ℕ} (e : Fin m ≃ Center h s × Fin d)

/-- Any center meets one label in each column. -/
theorem center_degree (c : Center h s) :
    (atVertex (scope e) (Sum.inl c)).card = d := by
  let f (x : Fin d) := e.symm (c,x)
  have hi : Function.Injective f := fun _ _ he =>
    congrArg Prod.snd (e.symm.injective he)
  have he : atVertex (scope e) (Sum.inl c) = Finset.univ.image f := by
    ext i
    simp only [atVertex,Finset.mem_filter,Finset.mem_univ,true_and,at_center,
      Finset.mem_image]
    constructor
    · intro hc
      exact ⟨(e i).2,by unfold f;rw [hc,Prod.mk.eta,e.symm_apply_apply]⟩
    rintro ⟨l,rfl⟩
    simp [f]
  rw [he,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

/-- Every nonisolated address has exactly s incident labels. -/
theorem fiber (l : Fin d) (t : Fin h) (c : Center h s) :
    (atVertex (scope e) (Sum.inr (l,t,mask c t))).card = s := by
  let f (x : Fin s) := e.symm (Function.update c t x,l)
  have hi : Function.Injective f := by
    intro x y he
    have hn := congrArg Prod.fst (e.symm.injective he)
    simpa using congrFun hn t
  have he : atVertex (scope e) (Sum.inr (l,t,mask c t)) = Finset.univ.image f := by
    ext i
    simp only [atVertex,Finset.mem_filter,Finset.mem_univ,true_and,at_aux,
      Finset.mem_image]
    constructor
    · rintro ⟨hl,hm⟩
      refine ⟨(e i).1 t,e.injective ?_⟩
      unfold f
      rw [e.apply_symm_apply]
      refine Prod.ext ?_ hl.symm
      funext u
      by_cases hu : u = t
      · subst u
        exact Function.update_self _ _ _
      exact (Function.update_of_ne hu _ _).trans (same hm hu).symm
    rintro ⟨x,rfl⟩
    simp [f,update]
  rw [he,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

/-- Every auxiliary variable either has no labels or belongs to a full fiber. -/
theorem aux_degree (v : Aux h s d) :
    (atVertex (scope e) (Sum.inr v)).card = 0 ∨
      (atVertex (scope e) (Sum.inr v)).card = s := by
  rcases (atVertex (scope e) (Sum.inr v)).eq_empty_or_nonempty with he|⟨i,hi⟩
  · exact Or.inl (by rw [he,Finset.card_empty])
  rcases v with ⟨l,t,w⟩
  simp only [atVertex,Finset.mem_filter] at hi
  have he := ((at_aux e i l t w).mp hi.2).2
  subst w
  exact Or.inr (fiber e l t _)

/-- When s dominates the number of columns the actual maximum is at most s. -/
theorem bound (hs : d ≤ s) (v : Site h s d) :
    (atVertex (scope e) v).card ≤ s := by
  rcases v with c|a
  · exact (center_degree e c).trans_le hs
  rcases aux_degree e a with h|h
  · exact h.trans_le (Nat.zero_le _)
  exact h.le

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
