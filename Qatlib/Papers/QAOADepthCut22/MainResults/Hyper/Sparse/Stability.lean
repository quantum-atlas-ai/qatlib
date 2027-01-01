/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Trim
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Edits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trimming is stable under bounded edits of tuple labels

If a retained edge changes status while its tuple is fixed, it meets
an edited star. Count retained edges in the old and the new graph,
using the degree cap in each.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {k D : ℕ}
  {T S : E → Fin (k+1) → V} {J B : E → Bool} {C : Finset E}

/-- Raw edits include arbitrary changes of sign or tuple, with the
same label counted just once if both change. -/
def changes (T S : E → Fin (k+1) → V) (J B : E → Bool) (C : Finset E) : Prop :=
  ∀ e ∉ C, T e = S e ∧ J e = B e

omit [Fintype E] [DecidableEq E] in
/-- All possible affected sites form a set of size at most twice the
number of edits times the arity. -/
theorem raw_sites (T S : E → Fin (k+1) → V) (C : Finset E) :
    (touched (support T) (support S) C).card ≤ 2 * (C.card * (k+1)) := by
  rw [touched,two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => width T e)
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => width S e))

/-- A kept clause outside the affected stars stays kept. -/
theorem keep_stable (h : changes T S J B C) {e : E} (he : e ∉ C)
    (hfar : e ∉ (touched (support T) (support S) C).biUnion
      fun v => starAt (trim T D) (Sum.inl v)) (hk : kept T D e) : kept S D e := by
  have hs : edited (support T) (support S) J B C := fun i hi =>
    ⟨by simp only [support,(h i hi).1],(h i hi).2⟩
  refine ⟨(h e he).1 ▸ hk.1,fun v hv => ?_⟩
  have hvt : v ∈ support T e := (hs e he).1.symm ▸ hv
  have hn : v ∉ touched (support T) (support S) C := fun hm =>
    hfar (Finset.mem_biUnion.mpr ⟨v,hm,(mem_starAt _).mpr
      ((real_incidence T e v).mpr ⟨hk,hvt⟩)⟩)
  rw [← star_same hs hn]
  exact hk.2 v hvt

/-- Edit multiplier for passing from raw tuples to the bounded-degree graph. -/
def trimFactor (k D : ℕ) := 1 + 4*(k+1)*(D+1)

/-- All changes after enforcing distinctness and degree constraints
are still controlled by the original edit count. -/
theorem stable (D : ℕ) (h : changes T S J B C) :
    ∃ G : Finset E, edited (trim T D) (trim S D) J B G ∧ G.card ≤ C.card * trimFactor k D := by
  let U := touched (support T) (support S) C
  let Y (R : E → Fin (k+1) → V) := U.biUnion fun v => starAt (trim R D) (Sum.inl v)
  have hy (R : E → Fin (k+1) → V) : (Y R).card ≤ 2 * (C.card * (k+1)) * (D+1) :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => trim_degree R D (Sum.inl v)).trans
      (Nat.mul_le_mul_right _ (raw_sites T S C))
  refine ⟨C ∪ (Y T ∪ Y S),?_,?_⟩
  · intro e he
    simp only [Finset.mem_union,not_or] at he
    have hk : kept T D e ↔ kept S D e := by
      refine ⟨keep_stable h he.1 he.2.1,keep_stable
        (J := B) (B := J) (fun i hi => ⟨(h i hi).1.symm,(h i hi).2.symm⟩) he.1 ?_⟩
      rw [touched,Finset.union_comm]
      exact he.2.2
    refine ⟨?_,(h e he.1).2⟩
    by_cases ht : kept T D e
    · simp only [trim,ite_eq_left ht,ite_eq_left (hk.mp ht),support,(h e he.1).1]
    · simp only [trim,ite_eq_right ht,ite_eq_right (mt hk.mpr ht)]
  · refine (Finset.card_union_le _ _).trans ((Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (hy T) (hy S))) _).trans ?_)
    exact le_of_eq (by unfold trimFactor;ring)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
