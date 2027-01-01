/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagTree
public import Qatlib.Papers.RiemannQITE25.MainResults.RecordPartition

@[expose] public section

/-!
# How many stored joins can share an interaction component?

A component can meet a join across two sectors only at a common
ancestor of two component wires, with the flag itself a third sector
beside the two child subtrees. A component of q wires can do this at
most q−1 times. This counts joint operations across the whole tree,
without assigning a gate to an individual uncomputation block.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.TreeCapacity

open FlagTree RecordPartition

variable {W : Type} [DecidableEq W]

/-- One charge if the component meets at least two of the left subtree,
the right subtree and the output wire of the join. -/
def charge (C : Finset W) (j : Fork W) : ℕ :=
  if j.tip ∈ C then
    if 0 < (j.left ∩ C).card + (j.right ∩ C).card then 1 else 0
  else if 0 < (j.left ∩ C).card ∧ 0 < (j.right ∩ C).card then 1 else 0

private theorem split_size {l r : FlagTree.Tree W} {w : W}
    (hd : Disjoint (wires l) (wires r)) (hl : w ∉ wires l) (hr : w ∉ wires r)
    (C : Finset W) :
    (wires (.join w l r) ∩ C).card = (wires l ∩ C).card + (wires r ∩ C).card +
      (if w ∈ C then 1 else 0) := by
  have h : Disjoint (wires l ∩ C) (wires r ∩ C) :=
    hd.mono Finset.inter_subset_left Finset.inter_subset_left
  by_cases hw : w ∈ C
  · have he : wires (.join w l r) ∩ C = insert w ((wires l ∩ C) ∪ (wires r ∩ C)) := by
      ext i
      by_cases hi : i = w <;> simp [hi,wires,hw]; tauto
    rw [he,Finset.card_insert_of_notMem (by simp [hl,hr]),Finset.card_union_of_disjoint h,
      ite_eq_left hw]
  · have he : wires (.join w l r) ∩ C = (wires l ∩ C) ∪ (wires r ∩ C) := by
      ext i
      by_cases hi : i = w <;> simp [hi,wires,hw]; tauto
    rw [he,Finset.card_union_of_disjoint h,ite_eq_right hw,add_zero]

/-- A component with q wires in the subtree incurs at most q−1 charges. -/
theorem component {T : FlagTree.Tree W} (hv : Valid T) (C : Finset W) :
    ((joins T).map (charge C)).sum ≤ (wires T ∩ C).card - 1 := by
  induction T with
  | leaf w => simp [joins]
  | join w l r il ir =>
    obtain ⟨hl,hr,hd,hw,hw'⟩ := hv
    have h₁ := il hl
    have h₂ := ir hr
    rw [split_size hd hw hw', joins, List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    simp only [charge]
    split_ifs <;> omega

variable [Fintype W]

/-- Number of components that cross the sectors of this join. -/
def load (p : W → W) (j : Fork W) : ℕ :=
  ∑ u ∈ colors p, charge (block p u) j

private theorem commute (p : W → W) (L : List (Fork W)) :
    (L.map (load p)).sum = ∑ u ∈ colors p, (L.map (charge (block p u))).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
    rfl

/-- In each record the total load on all joins is at most the number
of paid two-wire maps, including those acting on extra work wires. -/
theorem total {T : FlagTree.Tree W} (hv : Valid T) {p : W → W} {k : ℕ}
    (hp : Fintype.card W ≤ k + (colors p).card) :
    ((joins T).map (load p)).sum ≤ k := by
  rw [commute]
  refine le_trans ?_ (capacity hp)
  exact Finset.sum_le_sum fun u _ => (component hv _).trans
    (Nat.sub_le_sub_right (Finset.card_le_card Finset.inter_subset_right) _)

/-- Union of the interaction components reaching the selected wires. -/
def reach (p : W → W) (A : Finset W) : Finset W :=
  Finset.univ.filter fun i => p i ∈ A.image p

/-- Reachability separates complete interaction components. -/
theorem respects (p : W → W) (A : Finset W) : Respects p (reach p A) := by
  intro i j h
  simp [reach,h]

/-- Every seed wire belongs to its reached set. -/
theorem covers (p : W → W) (A : Finset W) : A ⊆ reach p A := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hi⟩

/-- If the load is zero, each child admits a component cut separating
all its wires from both other sectors of the same join. -/
theorem cuts {p : W → W} {j : Fork W} (h : load p j = 0) :
    Disjoint (reach p j.left) j.right ∧ j.tip ∉ reach p j.left ∧
    Disjoint (reach p j.right) j.left ∧ j.tip ∉ reach p j.right := by
  have hz (i : W) : charge (block p (p i)) j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have meet {A : Finset W} {i : W} (hi : i ∈ reach p A) : 0 < (A ∩ block p (p i)).card := by
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
    exact Finset.card_pos.mpr ⟨u,Finset.mem_inter.mpr ⟨hu,by simp [block,he]⟩⟩
  have hd : Disjoint (reach p j.left) (reach p j.right) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h₁ := meet hi
    have h₂ := meet hj
    have hu := hz i
    unfold charge at hu
    split_ifs at hu <;> omega
  have hu := hz j.tip
  rw [charge,ite_eq_left (by simp [block])] at hu
  refine ⟨hd.mono_right (covers _ _),?_,hd.symm.mono_right (covers _ _),?_⟩
  all_goals
    intro ht
    have := meet ht
    split_ifs at hu; omega

end Qatlib.Papers.RiemannQITE25.MainResults.TreeCapacity
