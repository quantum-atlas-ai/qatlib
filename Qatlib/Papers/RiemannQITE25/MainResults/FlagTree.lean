/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.WireSeparation

@[expose] public section

/-!
# The stored registers of a binary conjunction tree

For the fresh flags in Section 3.1 of arXiv:2504.01065v1, a leaf
records agreement with the requested control bit. A join stores the
conjunction of the leaves below it. Each physical wire occurs at most
once. Wires outside the tree are available as clean work bits.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagTree

open WireSeparation FlagObstruction

/-- A leaf or a binary conjunction with its own output wire. -/
inductive Tree (W : Type) where
  | leaf (w : W)
  | join (w : W) (l r : Tree W)

/-- The two subtrees and fresh output of one join. -/
structure Fork (W : Type) where
  /-- Physical wires in the left subtree. -/
  left : Finset W
  /-- Physical wires in the right subtree. -/
  right : Finset W
  /-- The flag written by the join. -/
  tip : W

variable {W : Type} [DecidableEq W]

/-- Matched control bits before the computation, excluding fresh wires. -/
def leaves : Tree W → Finset W
  | .leaf w => {w}
  | .join _ l r => leaves l ∪ leaves r

/-- All data and flag wires used by the tree. -/
def wires : Tree W → Finset W
  | .leaf w => {w}
  | .join w l r => insert w (wires l ∪ wires r)

/-- Freshness and disjointness of all physical wires. -/
def Valid : Tree W → Prop
  | .leaf _ => True
  | .join w l r => Valid l ∧ Valid r ∧ Disjoint (wires l) (wires r) ∧
      w ∉ wires l ∧ w ∉ wires r

/-- The list of stored joins, independent of their evaluation order. -/
def joins : Tree W → List (Fork W)
  | .leaf _ => []
  | .join w l r => ⟨wires l,wires r,w⟩ :: (joins l ++ joins r)

/-- A matched bit is stored precisely when all leaves below it match. -/
def code : Tree W → Finset W → Finset W
  | .leaf w, A => if w ∈ A then {w} else ∅
  | .join w l r, A =>
    (if leaves l ∪ leaves r ⊆ A then {w} else ∅) ∪ code l A ∪ code r A

/-- Each computational data label is a subset of the leaves. -/
abbrev Address (T : Tree W) := ↥((leaves T).powerset)

/-- The physical input of the erasure stage, with all conjunctions available. -/
def stored (T : Tree W) (x : Address T) : Bits W := fun i => decide (i ∈ code T x.val)

/-- The desired final label, resetting the work wires. -/
def clean (T : Tree W) (x : Address T) : Bits W := fun i => decide (i ∈ x.val)

/-- All control bits occur among the physical wires. -/
theorem leaf_subset (T : Tree W) : leaves T ⊆ wires T := by
  induction T with
  | leaf => exact Finset.Subset.refl _
  | join w l r il ir =>
    rw [leaves,wires]
    exact (Finset.union_subset_union il ir).trans (Finset.subset_insert _ _)

/-- Every nonempty tree contains at least one data bit. -/
theorem has_leaf (T : Tree W) : (leaves T).Nonempty := by
  induction T with
  | leaf w => exact ⟨w,by simp [leaves]⟩
  | join w l r il _ => exact il.mono (Finset.subset_union_left (s₂ := leaves r))

/-- The number of stored flags is one less than the number of leaves. -/
theorem count {T : Tree W} (hv : Valid T) :
    (joins T).length + 1 = (leaves T).card := by
  induction T with
  | leaf w => simp [joins,leaves]
  | join w l r il ir =>
    obtain ⟨hl,hr,hd,_,_⟩ := hv
    have hg := hd.mono (leaf_subset l) (leaf_subset r)
    simp only [joins,List.length_cons,List.length_append,leaves,
      Finset.card_union_of_disjoint hg,← il hl,← ir hr]
    omega

/-- The stored labels do not affect any wire outside the tree. -/
theorem code_subset (T : Tree W) (A : Finset W) : code T A ⊆ wires T := by
  induction T with
  | leaf w => by_cases h : w ∈ A <;> simp [code,wires,h]
  | join w l r il ir =>
    rw [wires,code]
    intro i hi
    simp only [Finset.mem_union] at hi
    simp only [Finset.mem_insert,Finset.mem_union]
    rcases hi with (h|h)|h
    · split at h
      · exact Or.inl (Finset.mem_singleton.mp h)
      · simp at h
    · exact Or.inr (Or.inl (il h))
    · exact Or.inr (Or.inr (ir h))

/-- All flags below a fully matched subtree are set. -/
theorem full {T : Tree W} {A : Finset W} (h : leaves T ⊆ A) :
    code T A = wires T := by
  induction T with
  | leaf w => simp [leaves] at h; simp [wires,code,h]
  | join w l r il ir =>
    rw [leaves] at h
    rw [code,ite_eq_left h,il (Finset.union_subset_iff.mp h).1,
      ir (Finset.union_subset_iff.mp h).2,wires]
    ext i
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto

/-- No flag below a wholly unmatched subtree is set. -/
theorem blank {T : Tree W} {A : Finset W} (h : Disjoint (leaves T) A) :
    code T A = ∅ := by
  induction T with
  | leaf w => simp [leaves] at h; simp [code,h]
  | join w l r il ir =>
    have h₀ : ¬ leaves l ∪ leaves r ⊆ A := by
      obtain ⟨i,hi⟩ := has_leaf (.join w l r)
      exact fun ha => Finset.disjoint_left.mp h hi (ha hi)
    rw [leaves,Finset.disjoint_union_left] at h
    simp [code,h₀,il h.1,ir h.2]

/-- Every original bit is retained at its own wire by the stored code. -/
theorem data_bit {T : Tree W} (hv : Valid T) (A : Finset W) {i : W}
    (hi : i ∈ leaves T) : i ∈ code T A ↔ i ∈ A := by
  induction T with
  | leaf w =>
    simp [leaves] at hi
    subst i
    by_cases hw : w ∈ A <;> simp [code,hw]
  | join w l r il ir =>
    obtain ⟨hl,hr,hd,hw,hw'⟩ := hv
    rw [leaves] at hi
    rw [code,Finset.mem_union,Finset.mem_union]
    rcases Finset.mem_union.mp hi with h|h
    · have hn : i ≠ w := fun he => hw (he ▸ leaf_subset l h)
      have hr' : i ∉ code r A :=
        fun he => Finset.disjoint_left.mp hd (leaf_subset l h) (code_subset r A he)
      split <;> simp [hn,hr',il hl h]
    · have hn : i ≠ w := fun he => hw' (he ▸ leaf_subset r h)
      have hl' : i ∉ code l A :=
        fun he => Finset.disjoint_left.mp hd (code_subset l A he) (leaf_subset r h)
      split <;> simp [hn,hl',ir hr h]

/-- Erasure retains the computational labels on the original wires. -/
theorem clean_eq {T : Tree W} (hv : Valid T) (x : Address T) (i : W) :
    clean T x i = if i ∈ leaves T then stored T x i else false := by
  by_cases hi : i ∈ leaves T
  · simp [clean,stored,hi,data_bit hv _ hi]
  · have hn : i ∉ x.val := fun h => hi (Finset.mem_powerset.mp x.property h)
    simp [clean,hn,hi]

/-- Distinct addresses give distinct labels after resetting all work bits. -/
theorem clean_injective (T : Tree W) : Function.Injective (clean T) := by
  intro x y h
  apply Subtype.ext
  ext i
  have he := congrFun h i
  simpa [clean] using he

end Qatlib.Papers.RiemannQITE25.MainResults.FlagTree
