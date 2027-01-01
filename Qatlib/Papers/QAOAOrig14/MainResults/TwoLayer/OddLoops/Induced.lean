/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Routes
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Edges

@[expose] public section

/-!
# A distinct induced cycle for every route assignment

The two choices have equal length. Divide the cyclic position by
seven to obtain the cell and take the remainder for the position
inside the chosen route.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

open SimpleGraph

/-- Cyclic numbering of the selected vertices. -/
def address (m : ℕ) : Fin (7*m+7) ≃ Pair m where
  toFun i := (⟨i.val / 7,by omega⟩,⟨i.val % 7,by omega⟩)
  invFun u := ⟨7*u.1.val+u.2.val,by omega⟩
  left_inv i := Fin.ext (by simp only; omega)
  right_inv u := Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))

variable {m : ℕ}

/-- The successor in the large cyclic register carries to the
next cell after exactly seven positions. -/
theorem address_step (i : Fin (7*m+7)) :
    address m (i+1) = advance (address m i) := by
  apply Prod.ext
  · apply Fin.ext
    simp only [address,Equiv.coe_fn_mk,advance,Fin.val_add_one,Fin.ext_iff,Fin.val_last,
      show (6:Fin 7).val = 6 by decide]
    split_ifs <;> simp only [Fin.val_add_one,Fin.ext_iff,Fin.val_last] <;>
      first | omega | split_ifs <;> omega
  · apply Fin.ext
    simp only [address,Equiv.coe_fn_mk,advance,Fin.val_add_one,Fin.ext_iff,Fin.val_last]
    split_ifs <;> omega

/-- Each bit vector chooses a chordless cycle of length seven
times the number of cells. -/
def induced (s : Fin (m+1) → Bool) : cycleGraph (7*m+7) ↪g graph m where
  toFun i := place s (address m i)
  inj' := (place_injective s).comp (address m).injective
  map_rel_iff' := by
    intro i j
    change (graph m).Adj (place s (address m i)) (place s (address m j)) ↔ _
    rw [Ring.adj_iff (n := 7*m+4)]
    constructor
    · intro h
      rcases route_only s _ _ h with he|he
      · exact Or.inr ((address m).injective (he.symm.trans (address_step i).symm))
      · exact Or.inl ((address m).injective (he.symm.trans (address_step j).symm))
    · rintro (rfl|rfl)
      · rw [address_step]
        exact (route_adj _ _).symm
      · rw [address_step]
        exact route_adj _ _

/-- The actual set of vertices of a selected cycle. -/
def support (s : Fin (m+1) → Bool) : Finset (Vertex m) :=
  Finset.univ.image (induced s)

/-- A local marker recovers the original bit from the vertex set. -/
theorem marker (s : Fin (m+1) → Bool) (j : Fin (m+1)) :
    (j,false,2) ∈ support s ↔ s j = true := by
  rw [support,Finset.mem_image]
  constructor
  · rintro ⟨i,_,he⟩
    change place s (address m i) = _ at he
    have hj : (address m i).1 = j := congrArg Prod.fst he
    have hx : pick (s (address m i).1) (address m i).2 = 2 :=
      congrArg (fun v : Vertex m => v.2.2) he
    rw [hj] at hx
    exact ((positions.2.2.2 _ _).mp hx).1
  · intro h
    refine ⟨(address m).symm (j,2),Finset.mem_univ _,?_⟩
    change place s (address m ((address m).symm (j,2))) = _
    rw [Equiv.apply_symm_apply]
    simp [place,h,pick]

/-- Distinct route choices give distinct cycles even after
forgetting the initial point and direction of traversal. -/
theorem support_injective (m : ℕ) : Function.Injective (support (m := m)) := by
  intro s t h
  funext j
  rw [Bool.eq_iff_iff,← marker,← marker,h]

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
