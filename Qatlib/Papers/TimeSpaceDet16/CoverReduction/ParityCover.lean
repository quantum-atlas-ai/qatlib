/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# The parity double cover and odd cycles

In [TimeSpaceDet16], Section 6, traversing an edge switches the sheet of the
double cover. We characterize liftability at fixed length and prove that
the two lifts of a root connect exactly when its component contains an odd
simple cycle. An odd cycle through the root gives a path in the cover no
longer than the cycle. These are graph reductions before any oracle access,
bounded-error connectivity test, or resource analysis.

[Pinned preprint](https://arxiv.org/abs/1610.00581v1)
-/

namespace Qatlib.Papers.TimeSpaceDet16.CoverReduction.ParityCover

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Each base edge lifts to edges joining opposite sheets. -/
def parityCover (G : SimpleGraph V) : SimpleGraph (V × ZMod 2) where
  Adj x y := G.Adj x.1 y.1 ∧ y.2 = x.2 + 1
  symm := ⟨by
    intro x y h
    have h' : G.Adj x.1 y.1 ∧ y.2 = x.2 + 1 := h
    exact ⟨h'.1.symm, by rw [h'.2, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]⟩⟩
  loopless := ⟨by
    intro x h
    exact (show G.Adj x.1 x.1 ∧ x.2 = x.2 + 1 from h).1.ne rfl⟩

/-- Forgetting the sheet projects a cover walk to a walk of the same length. -/
private def forgetSheet (G : SimpleGraph V) : parityCover G →g G where
  toFun := Prod.fst
  map_rel' h := h.1

/-- For a lifted walk the final sheet equals the initial sheet plus the base length modulo two. -/
private theorem sheet_eq_add_length {x y : V × ZMod 2} (p : (parityCover G).Walk x y) :
    y.2 = x.2 + (p.length : ZMod 2) := by
  induction p with
  | nil => simp
  | @cons x b y h p ih =>
    have hs : b.2 = x.2 + 1 := h.2
    rw [ih, hs, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    ac_rfl

/-- A base walk lifts from either sheet with the same length and the prescribed final parity. -/
private theorem exists_lift {u v : V} (p : G.Walk u v) (a : ZMod 2) :
    ∃ q : (parityCover G).Walk (u, a) (v, a + (p.length : ZMod 2)), q.length = p.length := by
  induction p generalizing a with
  | @nil u =>
    let q : (parityCover G).Walk (u, a) (u, a) := .nil
    have hend : (u, a) = (u, a + ((Walk.nil : G.Walk u u).length : ZMod 2)) := by simp
    exact ⟨q.copy rfl hend, Walk.length_copy q rfl hend⟩
  | @cons u b v h p ih =>
    obtain ⟨q, hq⟩ := ih (a + 1)
    have hstep : (parityCover G).Adj (u, a) (b, a + 1) := ⟨h, rfl⟩
    have hend : (v, a + 1 + (p.length : ZMod 2)) =
        (v, a + ((Walk.cons h p).length : ZMod 2)) := by
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one, Prod.mk.injEq, true_and]
      ac_rfl
    exact ⟨(Walk.cons hstep q).copy rfl hend,
      (Walk.length_copy (Walk.cons hstep q) rfl hend).trans (congrArg (· + 1) hq)⟩

/-- A walk of a fixed length exists between two lift vertices exactly when there is a base
walk of that length and the sheet difference agrees with its length modulo two. -/
theorem parity_cover_walk_iff (u v : V) (a b : ZMod 2) (n : ℕ) :
    (∃ q : (parityCover G).Walk (u, a) (v, b), q.length = n) ↔
      (∃ p : G.Walk u v, p.length = n) ∧ b = a + (n : ZMod 2) := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨⟨q.map (forgetSheet G), (Walk.length_map (forgetSheet G) q).trans hq⟩,
      hq ▸ sheet_eq_add_length q⟩
  · rintro ⟨⟨p, hp⟩, hb⟩
    subst n
    subst b
    exact exists_lift p a

/-- An odd closed walk contains an odd simple cycle in the same connected component, with
length at most that of the walk. Splitting at a repeated vertex preserves oddness on one side. -/
private theorem exists_odd_cycle_of_odd_walk {r : V} (p : G.Walk r r) (hp : Odd p.length) :
    ∃ (u : V) (c : G.Walk u u),
      G.Reachable r u ∧ c.IsCycle ∧ Odd c.length ∧ c.length ≤ p.length := by
  generalize hn : p.length = n
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    have hthree : 3 ≤ p.length := by
      have hn1 : p.length ≠ 1 := by
        intro h
        exact (p.adj_getVert_succ (i := 0) (by omega)).ne
          (by simpa only [p.getVert_zero, h, Nat.zero_add] using p.getVert_length.symm)
      obtain ⟨k, hk⟩ := hp
      omega
    by_cases hpath : p.tail.IsPath
    · exact ⟨r, p, .refl r, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hpath, hthree⟩,
        hp, hn.le⟩
    rw [Walk.isPath_iff_injective_get_support] at hpath
    classical
    simp only [Function.Injective, not_forall] at hpath
    obtain ⟨i, j, hij, hne⟩ := hpath
    have repeat_split (i j : Fin p.tail.support.length) (hlt : i.val < j.val)
        (heq : p.tail.support.get i = p.tail.support.get j) :
        ∃ (u : V) (c : G.Walk u u),
          G.Reachable r u ∧ c.IsCycle ∧ Odd c.length ∧ c.length ≤ n := by
      have hi' := Nat.le_of_lt_succ (lt_of_lt_of_eq i.isLt p.tail.length_support)
      have hj' := Nat.le_of_lt_succ (lt_of_lt_of_eq j.isLt p.tail.length_support)
      have hj : j.val + 1 ≤ p.length := by
        have htail := p.length_tail
        omega
      have hvertices : p.getVert (i.val + 1) = p.getVert (j.val + 1) := by
        rw [← p.getVert_tail, ← p.getVert_tail, Walk.getVert_eq_support_getElem _ hi',
          Walk.getVert_eq_support_getElem _ hj']
        exact heq
      let middle := ((p.drop (i.val + 1)).take (j.val - i.val)).copy rfl
        (show (p.drop (i.val + 1)).getVert (j.val - i.val) = p.getVert (i.val + 1) by
          rw [Walk.drop_getVert, show i.val + 1 + (j.val - i.val) = j.val + 1 by omega]
          exact hvertices.symm)
      let outer := (p.take (i.val + 1)).append ((p.drop (j.val + 1)).copy hvertices.symm rfl)
      have hm : middle.length = j.val - i.val := by
        simp only [middle, Walk.length_copy, Walk.take_length, Walk.drop_length,
          Nat.min_eq_left (show j.val - i.val ≤ p.length - (i.val + 1) by omega)]
      have ho : outer.length = i.val + 1 + (p.length - (j.val + 1)) := by
        simp only [outer, Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length,
          Nat.min_eq_left (show i.val + 1 ≤ p.length by omega)]
      by_cases hodd : Odd middle.length
      · obtain ⟨u, c, hr, hc, hcodd, hlen⟩ := ih middle.length (by omega) middle hodd rfl
        exact ⟨u, c, (p.take (i.val + 1)).reachable.trans hr, hc, hcodd, by omega⟩
      · have houtOdd : Odd outer.length := by
          rw [Nat.odd_iff] at hp hodd ⊢
          omega
        obtain ⟨u, c, hr, hc, hcodd, hlen⟩ := ih outer.length (by omega) outer houtOdd rfl
        exact ⟨u, c, hr, hc, hcodd, by omega⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact repeat_split i j hlt hij
    · exact repeat_split j i hgt hij.symm

/-- The two lifts of a root are connected exactly when its connected component contains an
odd simple cycle. The root may be outside the cycle itself. -/
theorem parity_cover_switch_iff_odd_cycle (r : V) :
    (parityCover G).Reachable (r, 0) (r, 1) ↔
      ∃ (u : V) (c : G.Walk u u), G.Reachable r u ∧ c.IsCycle ∧ Odd c.length := by
  constructor
  · rintro ⟨q⟩
    obtain ⟨⟨p, hp⟩, hs⟩ :=
      (parity_cover_walk_iff r r 0 1 q.length).mp ⟨q, rfl⟩
    have ho : Odd p.length := ZMod.natCast_eq_one_iff_odd.mp (by simpa [hp] using hs.symm)
    obtain ⟨u, c, hr, hc, ho, _⟩ := exists_odd_cycle_of_odd_walk p ho
    exact ⟨u, c, hr, hc, ho⟩
  · rintro ⟨u, c, ⟨p⟩, _, ho⟩
    let q := p.append (c.append p.reverse)
    have hq : Odd q.length := by
      simp only [q, Walk.length_append, Walk.length_reverse]
      rw [Nat.odd_iff] at ho ⊢
      omega
    obtain ⟨w, _⟩ := (parity_cover_walk_iff r r 0 1 q.length).mpr
      ⟨⟨q, rfl⟩, by simp [hq.natCast_zmod_two]⟩
    exact ⟨w⟩

/-- An odd cycle based at the root gives a simple path between the two sheets of length
at most the cycle length. No connectedness hypothesis on the whole graph is required. -/
theorem parity_cover_path_length_le_of_odd_cycle {r : V} (c : G.Walk r r)
    (_hc : c.IsCycle) (ho : Odd c.length) :
    ∃ q : (parityCover G).Walk (r, 0) (r, 1), q.IsPath ∧ q.length ≤ c.length := by
  classical
  obtain ⟨q, hq⟩ := (parity_cover_walk_iff r r 0 1 c.length).mpr
    ⟨⟨c, rfl⟩, by simp [ho.natCast_zmod_two]⟩
  exact ⟨q.bypass, q.bypass_isPath, q.length_bypass_le_length.trans hq.le⟩

end Qatlib.Papers.TimeSpaceDet16.CoverReduction.ParityCover
