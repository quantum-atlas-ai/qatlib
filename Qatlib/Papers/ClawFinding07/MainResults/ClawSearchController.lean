/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ClawFinding07.MainResults.QueryBound.ClawFind
public import Mathlib.Data.List.ProdSigma

@[expose] public section

/-!
# Claw-search controller

Figure 1 of arXiv:0708.2584v2 first splits one domain and then splits both. This
controller operates on the resulting finite ordered rectangle tree, selects the
first child accepted by repeated detection, and verifies any returned pair with
the original comparison at a leaf. The detection outcomes and per-call query
charges are inputs.
-/

set_option autoImplicit false

namespace Qatlib.Papers.ClawFinding07.MainResults.ClawSearchController

open scoped BigOperators

variable {X Y Z : Type} [DecidableEq Z]

/-- A pair of finite restrictions of the two input domains. -/
structure Rectangle (X Y : Type) where
  left : List X
  right : List Y

/-- The candidate pairs in a restricted domain. -/
def Rectangle.pairs (r : Rectangle X Y) : List (X × Y) := r.left.product r.right

/-- A finite ordered tree of rectangle subdivisions, with a repeat count at each branch. -/
inductive SearchTree (X Y : Type) where
  | leaf (r : Rectangle X Y)
  | branch {k : ℕ} (r : Rectangle X Y) (repetitions : ℕ) (child : Fin k → SearchTree X Y)

/-- The restricted domain associated with the current node. -/
def SearchTree.region : SearchTree X Y → Rectangle X Y
  | .leaf r => r
  | .branch r _ _ => r

/-- At each branch the children cover all candidate pairs and remain inside the parent. -/
def SearchTree.partitions : SearchTree X Y → Prop
  | .leaf _ => True
  | .branch r _ child =>
      (∀ i, (child i).region.pairs ⊆ r.pairs) ∧
        (∀ p ∈ r.pairs, ∃ i, p ∈ (child i).region.pairs) ∧
        ∀ i, (child i).partitions

/-- The input rectangle contains a pair with equal outputs. -/
def HasClaw (f : X → Z) (g : Y → Z) (r : Rectangle X Y) : Prop :=
  ∃ p ∈ r.pairs, f p.1 = g p.2

/-- Accept a child if any of its detector calls return true. -/
def accepts (detect : Rectangle X Y → ℕ → Bool) (t : ℕ) (r : Rectangle X Y) : Bool :=
  (List.range t).any (detect r)

/-- The earliest accepted child in the ordered candidate list. -/
def firstAccepted {k : ℕ} (detect : Rectangle X Y → ℕ → Bool) (t : ℕ)
    (child : Fin k → SearchTree X Y) : Option (Fin k) :=
  (List.finRange k).find? (fun i => accepts detect t (child i).region)

/-- The batch outcome needed for success at every live branch of this tree. -/
def SearchTree.ready (f : X → Z) (g : Y → Z) (detect : Rectangle X Y → ℕ → Bool) :
    SearchTree X Y → Prop
  | .leaf _ => True
  | .branch r t child =>
      (HasClaw f g r → ∃ i, accepts detect t (child i).region = true) ∧
        ∀ i, (child i).ready f g detect

/-- Search by descending into the first accepted child. Reserve the whole batch cost at each
visited branch and one comparison for every candidate pair in the terminal rectangle. -/
def run (f : X → Z) (g : Y → Z) (detect : Rectangle X Y → ℕ → Bool)
    (detectorQueries : Rectangle X Y → ℕ) : SearchTree X Y → Option (X × Y) × ℕ
  | .leaf r =>
      (r.pairs.find? (fun p => decide (f p.1 = g p.2)), r.pairs.length)
  | .branch _ t child =>
      let batch := t * ∑ i, detectorQueries (child i).region
      match firstAccepted detect t child with
      | none => (none, batch)
      | some i =>
        let result := run f g detect detectorQueries (child i)
        (result.1, batch + result.2)

/-- Reserve the largest child budget at each branch, including all sibling detection calls. -/
def SearchTree.budget (detectorQueries : Rectangle X Y → ℕ) : SearchTree X Y → ℕ
  | .leaf r => r.pairs.length
  | .branch _ t child =>
      (t * ∑ i, detectorQueries (child i).region) +
        Finset.univ.sup (fun i => (child i).budget detectorQueries)

/-- No search path exceeds the recursive worst-case query allowance. -/
theorem run_queries_le (f : X → Z) (g : Y → Z) (detect : Rectangle X Y → ℕ → Bool)
    (q : Rectangle X Y → ℕ) (tree : SearchTree X Y) :
    (run f g detect q tree).2 ≤ tree.budget q := by
  induction tree with
  | leaf r => exact Nat.le_refl r.pairs.length
  | branch _ t child ih =>
    rw [run, SearchTree.budget]
    split
    · exact Nat.le_add_right _ _
    · rename_i i _
      exact Nat.add_le_add_left ((ih i).trans
        (Finset.le_sup (f := fun j => (child j).budget q) (Finset.mem_univ i))) _

/-- Soundness needs only rectangle containment and the verified leaf comparison. -/
theorem run_sound (f : X → Z) (g : Y → Z) (detect : Rectangle X Y → ℕ → Bool)
    (q : Rectangle X Y → ℕ) (tree : SearchTree X Y) (ht : tree.partitions) (p : X × Y)
    (hp : (run f g detect q tree).1 = some p) :
    p ∈ tree.region.pairs ∧ f p.1 = g p.2 := by
  induction tree with
  | leaf r =>
    change r.pairs.find? (fun a => decide (f a.1 = g a.2)) = some p at hp
    exact ⟨List.mem_of_find?_eq_some hp,
      of_decide_eq_true (List.find?_some (p := fun a : X × Y => decide (f a.1 = g a.2)) hp)⟩
  | branch _ t child ih =>
    rw [SearchTree.partitions] at ht
    rw [run] at hp
    split at hp
    · simp at hp
    · rename_i i _
      obtain ⟨hm, he⟩ := ih i (ht.2.2 i) hp
      exact ⟨ht.1 i hm, he⟩

/-- If the detector is one-sided and each live batch finds a candidate, the controller
descends only through rectangles with claws and returns a verified claw. -/
theorem run_complete (f : X → Z) (g : Y → Z) (detect : Rectangle X Y → ℕ → Bool)
    (q : Rectangle X Y → ℕ) (hside : ∀ r t, detect r t = true → HasClaw f g r)
    (tree : SearchTree X Y) (hready : tree.ready f g detect) (hc : HasClaw f g tree.region) :
    ∃ p, (run f g detect q tree).1 = some p := by
  induction tree with
  | leaf r =>
    obtain ⟨p, hp, he⟩ := hc
    cases h : r.pairs.find? (fun a => decide (f a.1 = g a.2)) with
    | none =>
      have hfalse := List.find?_eq_none.mp h p hp
      exact False.elim (hfalse (decide_eq_true he))
    | some p => exact ⟨p, h⟩
  | branch r t child ih =>
    rw [SearchTree.ready] at hready
    obtain ⟨j, hj⟩ := hready.1 hc
    cases h : firstAccepted detect t child with
    | none => exact False.elim (List.find?_eq_none.mp h j (List.mem_finRange j) hj)
    | some i =>
      have haccepted : accepts detect t (child i).region = true :=
        List.find?_some (p := fun j => accepts detect t (child j).region) h
      obtain ⟨attempt, _, htrue⟩ := List.any_eq_true.mp haccepted
      obtain ⟨p, hp⟩ := ih i (hready.2 i) (hside _ attempt htrue)
      exact ⟨p, by simp only [run, h, hp]⟩

end Qatlib.Papers.ClawFinding07.MainResults.ClawSearchController
