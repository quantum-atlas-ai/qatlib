/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Read

@[expose] public section

/-!
# Permutations account for all encodings of one occupied word
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

variable (x : Small z r h)

/-- List a word's occupied entries in any prescribed order. -/
def listAt (e : Fin k ≃ ↥(support x)) (j : Fin k) :=
  ((e j).val,x.val (e j).val)

theorem listAt_injective : Function.Injective (listAt (k:=k) x) := by
  intro e f h
  apply Equiv.ext
  intro j
  exact Subtype.ext (congrArg Prod.fst (congrFun h j))

theorem valid_list (e : Fin k ≃ ↥(support x)) : Valid z (listAt x e) := by
  constructor
  · exact fun _ _ h => e.injective (Subtype.ext h)
  · exact fun i => (Finset.mem_filter.mp (e i).property).2

theorem decode_list (hk : k ≤ h) (e : Fin k ≃ ↥(support x)) :
    decode z hk (listAt x e) = x := by
  apply Subtype.ext
  rw [(valid_list x e).decode_val]
  funext i
  by_cases hi : x.val i = z
  · rw [hi]
    by_contra hne
    obtain ⟨j,hj⟩ := ((valid_list x e).occurs i).mp hne
    change (e j).val = i at hj
    exact (Finset.mem_filter.mp (e j).property).2 (hj ▸ hi)
  · let i' : ↥(support x) := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have he := (valid_list x e).read (e.symm i')
    simp only [listAt,e.apply_symm_apply] at he
    exact he

theorem Valid.mem_range (hv : Valid z p) (hk : k ≤ h) (he : decode z hk p = x) :
    p ∈ Set.range (listAt (k:=k) x) := by
  subst x
  let f : Fin k → ↥(support (decode z hk p)) := fun j =>
    ⟨(p j).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [hv.decode_val,hv.read]
      exact hv.2 _⟩⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_coe,hv.card,Fintype.card_fin]
    exact ⟨fun i j hij => hv.1 (congrArg Subtype.val hij),rfl⟩
  refine ⟨Equiv.ofBijective f hf,?_⟩
  funext j
  exact Prod.ext rfl (by
    change (decode z hk p).val (p j).1 = (p j).2
    rw [hv.decode_val,hv.read])

end Qatlib.Papers.LindbladSim16.MainResults.Draw
