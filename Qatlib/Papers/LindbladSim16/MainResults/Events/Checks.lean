/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Events.Key

@[expose] public section

/-!
# Adjacent collisions and the count cutoff in a sorted event array
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Events

open Qatlib.Papers.LindbladSim16.MainResults

variable {I X Y : Type} {n r h k b d g : ℕ}

/-- Adjacent active times must be strictly decreasing. -/
def Local (x : Fin (n+1) → Event r X) :=
  ∀ i : Fin n, Apart (x i.castSucc) (x i.succ)

theorem adjacent {x : Fin (n+1) → Event r X} (hx : Monotone (fun i => key (x i))) :
    Unique x ↔ Local x := by
  constructor
  · intro h i hl hr he
    have hi := h _ _ hl hr he
    simp [Fin.ext_iff] at hi
  · intro hl
    rw [unique_iff,List.pairwise_ofFn]
    intro i j hij
    let l : Fin n := ⟨i.val,by omega⟩
    have he : l.castSucc = i := rfl
    have h₁ : key (x i) ≤ key (x l.succ) := hx (show i ≤ l.succ by simp [l,Fin.le_def])
    have h₂ : key (x l.succ) ≤ key (x j) := hx (show l.succ ≤ j from hij)
    have h₃ := hl l
    rw [he,apart_key h₁] at h₃
    rw [apart_key (h₁.trans h₂)]
    rcases h₃ with hlt | hs
    · exact .inl (hlt.trans_le h₂)
    · right
      have hh : ¬ (x j).1 = true := fun hj => by
        have hv := (active _).mp (h₂.trans_lt ((active _).mpr hj))
        exact Bool.false_ne_true (hs.symm.trans hv)
      exact Bool.eq_false_iff.mpr hh

/-- Number of live ports. -/
def live (x : Fin n → Event r X) :=
  ((List.ofFn x).filter (fun e => e.1)).length

theorem live_eq (x : Fin n → Event r X) :
    live x = ∑ i, if (x i).1 then 1 else 0 := by
  induction n with
  | zero => simp [live]
  | succ n ih =>
    rw [Fin.sum_univ_succ,←ih]
    cases hh : (x 0).1 <;> simp [live,List.ofFn_succ,hh,add_comm]

theorem live_sort (x : Fin (Bitonic.ports d) → Event r X) :
    live (Bitonic.sort key d x) = live x :=
  ((Bitonic.sort_perm key d x).filter (fun e : Event r X => e.1)).length_eq

/-- An ordered array has a unique active prefix. -/
theorem active_iff {x : Fin n → Event r X} (hx : Monotone (fun i => key (x i)))
    (i : Fin n) : (x i).1 = true ↔ i.val < live x := by
  let S := Finset.univ.filter fun j => (x j).1 = true
  have he : live x = S.card := by
    unfold S
    rw [live_eq,Finset.card_filter]
  rw [he]
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(active _).mp
        ((hx (Finset.mem_Iic.mp hj)).trans_lt ((active _).mpr hi))⟩
    have hb := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hb
    exact hb
  · intro hi
    by_contra hne
    have hsub : S ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra h
      exact hne ((active _).mp ((hx (le_of_not_gt h)).trans_lt
        ((active _).mpr (Finset.mem_filter.mp hj).2)))
    have hb := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hb
    omega

end Qatlib.Papers.LindbladSim16.MainResults.Events
