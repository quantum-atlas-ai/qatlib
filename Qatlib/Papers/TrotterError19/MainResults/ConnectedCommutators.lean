/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

import Lean.Elab.Tactic.Omega

/-!
# Connected support in nested commutators

[ChildsEtAl2021Trotter], [fixed preprint](https://arxiv.org/pdf/1912.08854v3),
Appendix E, Eqs. (221)–(223), restricts a nonzero nested term to labels
whose supports intersect the accumulated support at each step. If each
term has support of size at most `k`, `p` brackets touch at most
`k + p*(k-1)` sites.
-/

@[expose] public section

namespace Qatlib.Papers.TrotterError19

variable {I S A : Type*} [DecidableEq S] [Ring A]

/-- The initial term and the outer commutator labels in reverse application order. -/
def rightNested (H : I → A) (seed : I) : List I → A
  | [] => H seed
  | i :: rest => H i * rightNested H seed rest - rightNested H seed rest * H i

/-- The union of all site sets used by the commutator word. -/
def commutatorSites (sites : I → Finset S) (seed : I) : List I → Finset S
  | [] => sites seed
  | i :: rest => sites i ∪ commutatorSites sites seed rest

/-- Each new outer term meets the union accumulated by the inner word. -/
def commutatorConnected (sites : I → Finset S) (seed : I) : List I → Prop
  | [] => True
  | i :: rest => ¬ Disjoint (sites i) (commutatorSites sites seed rest) ∧
      commutatorConnected sites seed rest

private theorem commute_rightNested_of_disjoint (H : I → A) (sites : I → Finset S)
    (hlocal : ∀ i j, Disjoint (sites i) (sites j) → Commute (H i) (H j))
    (i seed : I) (rest : List I)
    (hd : Disjoint (sites i) (commutatorSites sites seed rest)) :
    Commute (H i) (rightNested H seed rest) := by
  induction rest with
  | nil => exact hlocal _ _ hd
  | cons j rest ih =>
    change Disjoint (sites i) (sites j ∪ commutatorSites sites seed rest) at hd
    have hj := hlocal i j (Finset.disjoint_union_right.mp hd).1
    have hr := ih (Finset.disjoint_union_right.mp hd).2
    exact (hj.mul_right hr).sub_right (hr.mul_right hj)

/-- A nonzero term requires overlap at every bracket. -/
theorem connected_of_rightNested_ne_zero (H : I → A) (sites : I → Finset S)
    (hlocal : ∀ i j, Disjoint (sites i) (sites j) → Commute (H i) (H j))
    (seed : I) (rest : List I) (hn : rightNested H seed rest ≠ 0) :
    commutatorConnected sites seed rest := by
  induction rest with
  | nil => trivial
  | cons i rest ih =>
    refine ⟨?_, ih ?_⟩
    · intro hd
      exact hn (sub_eq_zero.mpr (commute_rightNested_of_disjoint H sites hlocal i seed rest hd).eq)
    · intro hz
      exact hn (by simp [rightNested, hz])

/-- A connected word can add at most `k - 1` fresh sites with every new label. -/
theorem commutator_sites_card_le (sites : I → Finset S) (k : ℕ)
    (hk : ∀ i, (sites i).card ≤ k) (seed : I) (rest : List I)
    (hc : commutatorConnected sites seed rest) :
    (commutatorSites sites seed rest).card ≤ k + rest.length * (k - 1) := by
  induction rest with
  | nil => simpa [commutatorSites] using hk seed
  | cons i rest ih =>
    change ¬ Disjoint (sites i) (commutatorSites sites seed rest) ∧ _ at hc
    have hcard := Finset.card_union_add_card_inter (sites i) (commutatorSites sites seed rest)
    have hpositive : 0 < (sites i ∩ commutatorSites sites seed rest).card := by
      exact Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hc.1)
    have hrest := ih hc.2
    have hsite := hk i
    simp only [commutatorSites, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end Qatlib.Papers.TrotterError19
