/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Basic

/-!
# A witness-preserving scan of two sorted lists

The scan advances the smaller front key and returns the original payload
when it reaches an equal pair. It charges one comparison round per pair
of front keys examined. Each round makes at most two strict comparisons.
-/

@[expose] public section

namespace Qatlib.Concepts.JoinWalk.SortedJoin

variable {A B K : Type*} [LinearOrder K]

/-- A matching payload pair is present in the two lists. -/
def ContainsMatch (leftKey : A → K) (rightKey : B → K) (left : List A) (right : List B) : Prop :=
  ∃ a ∈ left, ∃ b ∈ right, leftKey a = rightKey b

/-- A bounded scan, returning the matching pair when one is found and its comparison rounds. -/
def scan (leftKey : A → K) (rightKey : B → K) :
    ℕ → List A → List B → Option (A × B) × ℕ
  | fuel + 1, a :: left, b :: right =>
    if leftKey a < rightKey b then
      let result := scan leftKey rightKey fuel left (b :: right)
      (result.1, result.2 + 1)
    else if rightKey b < leftKey a then
      let result := scan leftKey rightKey fuel (a :: left) right
      (result.1, result.2 + 1)
    else
      (some (a, b), 1)
  | _, _, _ => (none, 0)

/-- Each comparison round consumes one available step. -/
theorem scan_rounds_le (leftKey : A → K) (rightKey : B → K)
    (fuel : ℕ) (left : List A) (right : List B) :
    (scan leftKey rightKey fuel left right).2 ≤ fuel := by
  induction fuel generalizing left right with
  | zero => simp [scan]
  | succ fuel ih =>
    cases left with
    | nil => simp [scan]
    | cons a left =>
      cases right with
      | nil => simp [scan]
      | cons b right =>
        simp only [scan]
        split
        · exact Nat.succ_le_succ (ih _ _)
        · split
          · exact Nat.succ_le_succ (ih _ _)
          · exact Nat.succ_le_succ (Nat.zero_le _)

/-- A returned payload pair occurs in the inputs and has equal keys. -/
theorem scan_sound (leftKey : A → K) (rightKey : B → K)
    (fuel : ℕ) (left : List A) (right : List B) {a : A} {b : B}
    (h : (scan leftKey rightKey fuel left right).1 = some (a, b)) :
    a ∈ left ∧ b ∈ right ∧ leftKey a = rightKey b := by
  induction fuel generalizing left right with
  | zero => simp [scan] at h
  | succ fuel ih =>
    cases left with
    | nil => simp [scan] at h
    | cons first rest =>
      cases right with
      | nil => simp [scan] at h
      | cons second tail =>
        simp only [scan] at h
        split at h
        · obtain ⟨ha, hb, he⟩ := ih _ _ h
          exact ⟨List.mem_cons_of_mem _ ha, hb, he⟩
        · rename_i hleft
          split at h
          · obtain ⟨ha, hb, he⟩ := ih _ _ h
            exact ⟨ha, List.mem_cons_of_mem _ hb, he⟩
          · rename_i hright
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨by simp, by simp, le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)⟩

/-- A sufficiently long scan of the sorted inputs succeeds whenever a matching pair exists. -/
theorem scan_complete (leftKey : A → K) (rightKey : B → K)
    (fuel : ℕ) (left : List A) (right : List B)
    (hbudget : left.length + right.length ≤ fuel)
    (hleft : left.Pairwise (fun a b => leftKey a ≤ leftKey b))
    (hright : right.Pairwise (fun a b => rightKey a ≤ rightKey b))
    (hmatch : ContainsMatch leftKey rightKey left right) :
    (scan leftKey rightKey fuel left right).1.isSome = true := by
  induction fuel generalizing left right with
  | zero =>
    obtain ⟨a, ha, b, hb, _⟩ := hmatch
    have h₁ := List.length_pos_of_mem ha
    have h₂ := List.length_pos_of_mem hb
    omega
  | succ fuel ih =>
    cases left with
    | nil => simp [ContainsMatch] at hmatch
    | cons a left =>
      cases right with
      | nil => simp [ContainsMatch] at hmatch
      | cons b right =>
        have hl := List.pairwise_cons.mp hleft
        have hr := List.pairwise_cons.mp hright
        simp only [scan]
        split
        · rename_i hlt
          apply ih left (b :: right) (by simp only [List.length_cons] at *; omega) hl.2 hright
          obtain ⟨x, hx, y, hy, he⟩ := hmatch
          rcases List.mem_cons.mp hx with rfl | hx
          · have hmin : rightKey b ≤ rightKey y := by
              rcases List.mem_cons.mp hy with rfl | hy
              · exact le_rfl
              · exact hr.1 _ hy
            exact ((hlt.trans_le hmin).ne he).elim
          · exact ⟨x, hx, y, hy, he⟩
        · split
          · rename_i hlt
            apply ih (a :: left) right (by simp only [List.length_cons] at *; omega) hleft hr.2
            obtain ⟨x, hx, y, hy, he⟩ := hmatch
            rcases List.mem_cons.mp hy with rfl | hy
            · have hmin : leftKey a ≤ leftKey x := by
                rcases List.mem_cons.mp hx with rfl | hx
                · exact le_rfl
                · exact hl.1 _ hx
              exact ((hlt.trans_le hmin).ne he.symm).elim
            · exact ⟨x, hx, y, hy, he⟩
          · rfl

/-- Scanning two sorted lists uses at most their combined number of stored rows
as comparison rounds, and finds every possible matching key in the decision sense. -/
theorem scan_bound_and_complete (leftKey : A → K) (rightKey : B → K)
    (left : List A) (right : List B)
    (hleft : left.Pairwise (fun a b => leftKey a ≤ leftKey b))
    (hright : right.Pairwise (fun a b => rightKey a ≤ rightKey b)) :
    let result := scan leftKey rightKey (left.length + right.length) left right
    result.2 ≤ left.length + right.length ∧
      (result.1.isSome = true ↔ ContainsMatch leftKey rightKey left right) := by
  refine ⟨scan_rounds_le leftKey rightKey _ _ _, ?_⟩
  constructor
  · intro h
    cases hscan : (scan leftKey rightKey (left.length + right.length) left right).1 with
    | none => simp [hscan] at h
    | some pair =>
      obtain ⟨ha, hb, he⟩ := scan_sound leftKey rightKey _ _ _ hscan
      exact ⟨pair.1, ha, pair.2, hb, he⟩
  · exact scan_complete leftKey rightKey _ _ _ le_rfl hleft hright

end Qatlib.Concepts.JoinWalk.SortedJoin
