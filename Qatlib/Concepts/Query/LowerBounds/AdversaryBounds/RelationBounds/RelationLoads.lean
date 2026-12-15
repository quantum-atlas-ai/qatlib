/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bipartite input relations and changed-coordinate loads

The two vertex types label opposite sides of a promise, and each vertex carries its input
word. The relation is a finite set of pairs. Its load bound is the maximum of the products
of the two changed-coordinate degrees, taken only at changed coordinates of related pairs.
The counting estimate supplies the edgewise refinement of [Ambainis2002], Theorem 6
([arXiv](https://arxiv.org/abs/quant-ph/0002066v1)).
-/

@[expose] public section

open Finset

namespace Qatlib.Concepts.AdversaryBounds.RelationBounds

/-- A finite bipartite relation whose vertices carry query words over a common alphabet. -/
structure InputRelation (X Y I A : Type*) where
  /-- Word on the left promise side. -/
  leftWord : X → I → A
  /-- Word on the right promise side. -/
  rightWord : Y → I → A
  /-- Pairs on which progress is measured, each counted once. -/
  edges : Finset (X × Y)

namespace InputRelation

variable {X Y I A : Type*} (R : InputRelation X Y I A)

/-- Degree of a left vertex in the input relation. -/
def leftDegree [DecidableEq X] (x : X) : ℕ := (R.edges.filter (·.1 = x)).card

/-- Degree of a right vertex in the input relation. -/
def rightDegree [DecidableEq Y] (y : Y) : ℕ := (R.edges.filter (·.2 = y)).card

/-- Minimum degree on the nonempty left promise side. -/
def minLeftDegree [Fintype X] [Nonempty X] [DecidableEq X] : ℕ :=
  univ.inf' univ_nonempty R.leftDegree

/-- Minimum degree on the nonempty right promise side. -/
def minRightDegree [Fintype Y] [Nonempty Y] [DecidableEq Y] : ℕ :=
  univ.inf' univ_nonempty R.rightDegree

/-- A query coordinate together with a related pair disagreeing at that coordinate. -/
def changes [Fintype I] [DecidableEq A] : Finset (I × (X × Y)) :=
  (univ ×ˢ R.edges).filter fun q => R.leftWord q.2.1 q.1 ≠ R.rightWord q.2.2 q.1

/-- The number of related right vertices with a different symbol at a left vertex's coordinate. -/
def leftLoad [Fintype I] [DecidableEq A] [DecidableEq I] [DecidableEq X]
    (i : I) (x : X) : ℕ :=
  (R.changes.filter (fun q => (q.1, q.2.1) = (i, x))).card

/-- The number of related left vertices with a different symbol at a right vertex's coordinate. -/
def rightLoad [Fintype I] [DecidableEq A] [DecidableEq I] [DecidableEq Y]
    (i : I) (y : Y) : ℕ :=
  (R.changes.filter (fun q => (q.1, q.2.2) = (i, y))).card

/-- The largest product of the two local loads at a changed coordinate of an edge. An empty
set of changes has maximum zero. -/
def maxLoadProduct [Fintype I] [DecidableEq A] [DecidableEq I] [DecidableEq X]
    [DecidableEq Y] : ℕ :=
  R.changes.sup fun q => R.leftLoad q.1 q.2.1 * R.rightLoad q.1 q.2.2

/-- Summing the sizes of the fibers of a map counts each element exactly once. -/
private theorem sum_fiber_card {S B : Type*} [Fintype B] [DecidableEq B]
    (s : Finset S) (f : S → B) :
    ∑ b, (s.filter (fun q => f q = b)).card = s.card := by
  simpa only [card_eq_sum_ones] using
    (sum_fiberwise_of_maps_to (s := s) (t := univ) (g := f)
      (fun _ _ => mem_univ _) (fun _ => (1 : ℕ)))

/-- A common lower bound for left degrees times the number of left vertices bounds the edge count. -/
theorem left_card_mul_le_edges [Fintype X] [DecidableEq X] {m : ℕ}
    (hm : ∀ x, m ≤ R.leftDegree x) : Fintype.card X * m ≤ R.edges.card := by
  calc
    Fintype.card X * m = ∑ _ : X, m := by simp
    _ ≤ ∑ x, R.leftDegree x := sum_le_sum fun x _ => hm x
    _ = R.edges.card := sum_fiber_card _ Prod.fst

/-- A common lower bound for right degrees times the number of right vertices bounds the edge count. -/
theorem right_card_mul_le_edges [Fintype Y] [DecidableEq Y] {m : ℕ}
    (hm : ∀ y, m ≤ R.rightDegree y) : Fintype.card Y * m ≤ R.edges.card := by
  calc
    Fintype.card Y * m = ∑ _ : Y, m := by simp
    _ ≤ ∑ y, R.rightDegree y := sum_le_sum fun y _ => hm y
    _ = R.edges.card := sum_fiber_card _ Prod.snd

variable [Fintype I] [DecidableEq I] [DecidableEq X] [DecidableEq Y] [DecidableEq A]

/-- A bound on the local load product at every changed edge gives the same bound on its maximum.
In particular, separate bounds for the two sides can be multiplied to prove this hypothesis. -/
theorem max_load_product_le {L : ℕ}
    (h : ∀ i x y, (x, y) ∈ R.edges → R.leftWord x i ≠ R.rightWord y i →
      R.leftLoad i x * R.rightLoad i y ≤ L) :
    R.maxLoadProduct ≤ L := by
  apply Finset.sup_le
  rintro ⟨i, x, y⟩ hq
  obtain ⟨hedge, hne⟩ := mem_filter.mp hq
  exact h i x y (mem_product.mp hedge).2 hne

omit [DecidableEq I] [DecidableEq X] [DecidableEq Y] in
/-- Re-encoding symbols with a coordinatewise injection preserves the complete set of
changed edge-coordinates. The relation and both degree functions use the same edge set. -/
theorem changes_encode {B : Type*} [DecidableEq B] (encode : I → A ↪ B) :
    ({ leftWord := fun x i => encode i (R.leftWord x i)
       rightWord := fun y i => encode i (R.rightWord y i)
       edges := R.edges } : InputRelation X Y I B).changes = R.changes := by
  ext q
  simp [changes]

/-- Any changed edge-coordinate witnesses a positive maximum load product. -/
theorem max_load_product_pos (h : R.changes.Nonempty) : 0 < R.maxLoadProduct := by
  obtain ⟨q, hq⟩ := h
  have hl : 0 < R.leftLoad q.1 q.2.1 := card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
  have hr : 0 < R.rightLoad q.1 q.2.2 := card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
  have hle : R.leftLoad q.1 q.2.1 * R.rightLoad q.1 q.2.2 ≤ R.maxLoadProduct :=
    le_sup (f := fun r => R.leftLoad r.1 r.2.1 * R.rightLoad r.1 r.2.2) hq
  exact (Nat.mul_pos hl hr).trans_le hle

/-- Splitting the squared amplitude at each vertex-coordinate equally over its nonempty fiber
never increases the total squared mass. Empty fibers contribute zero. -/
private theorem fiber_energy_le {S B : Type*} [Fintype B] [DecidableEq B]
    (s : Finset S) (f : S → B) (a : B → ℝ) :
    (∑ q ∈ s, (a (f q) / Real.sqrt ((s.filter (fun r => f r = f q)).card : ℝ)) ^ 2)
      ≤ ∑ b, a b ^ 2 := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := f) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro b _
  let fiber := s.filter (fun r => f r = b)
  change (∑ q ∈ fiber, (a (f q) / Real.sqrt ((s.filter (fun r => f r = f q)).card : ℝ)) ^ 2)
    ≤ a b ^ 2
  calc
    _ = ∑ _q ∈ fiber, (a b / Real.sqrt (fiber.card : ℝ)) ^ 2 := by
      apply sum_congr rfl
      intro q hq
      rw [(mem_filter.mp hq).2]
    _ ≤ _ := by
      by_cases h : fiber.card = 0
      · simp [card_eq_zero.mp h, sq_nonneg]
      · have hp : (0 : ℝ) < fiber.card := by exact_mod_cast Nat.pos_of_ne_zero h
        rw [sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt hp.le, ← mul_div_assoc]
        exact (mul_div_cancel_left₀ _ hp.ne').le

/-- The sum of products of coordinate amplitudes on changed edges is bounded by the square root
of the maximum local load product times the Euclidean masses on the two sides. -/
theorem changed_sum_le [Fintype X] [Fintype Y] (a : I → X → ℝ) (b : I → Y → ℝ)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i y, 0 ≤ b i y) :
    (∑ q ∈ R.changes, a q.1 q.2.1 * b q.1 q.2.2) ≤
      Real.sqrt R.maxLoadProduct * Real.sqrt (∑ x, ∑ i, a i x ^ 2) *
        Real.sqrt (∑ y, ∑ i, b i y ^ 2) := by
  let u := fun q : I × (X × Y) => a q.1 q.2.1 / Real.sqrt (R.leftLoad q.1 q.2.1)
  let v := fun q : I × (X × Y) => b q.1 q.2.2 / Real.sqrt (R.rightLoad q.1 q.2.2)
  have hu : (∑ q ∈ R.changes, u q ^ 2) ≤ ∑ x, ∑ i, a i x ^ 2 := by
    rw [sum_comm]
    simpa only [Fintype.sum_prod_type, u, leftLoad] using
      fiber_energy_le R.changes (fun q => (q.1, q.2.1)) (fun p => a p.1 p.2)
  have hv : (∑ q ∈ R.changes, v q ^ 2) ≤ ∑ y, ∑ i, b i y ^ 2 := by
    rw [sum_comm]
    simpa only [Fintype.sum_prod_type, v, rightLoad] using
      fiber_energy_le R.changes (fun q => (q.1, q.2.2)) (fun p => b p.1 p.2)
  calc
    _ ≤ ∑ q ∈ R.changes, Real.sqrt R.maxLoadProduct * (u q * v q) := by
      apply sum_le_sum
      intro q hq
      have hl : 0 < R.leftLoad q.1 q.2.1 := card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
      have hr : 0 < R.rightLoad q.1 q.2.2 := card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
      have hl' : (0 : ℝ) < R.leftLoad q.1 q.2.1 := by exact_mod_cast hl
      have hr' : (0 : ℝ) < R.rightLoad q.1 q.2.2 := by exact_mod_cast hr
      have hmul : (R.leftLoad q.1 q.2.1 : ℝ) * R.rightLoad q.1 q.2.2 ≤ R.maxLoadProduct := by
        exact_mod_cast
          (le_sup (f := fun r => R.leftLoad r.1 r.2.1 * R.rightLoad r.1 r.2.2) hq)
      have hs := Real.sqrt_le_sqrt hmul
      rw [Real.sqrt_mul hl'.le] at hs
      calc
        _ = (Real.sqrt (R.leftLoad q.1 q.2.1) * Real.sqrt (R.rightLoad q.1 q.2.2)) *
            (u q * v q) := by
          dsimp [u, v]
          field_simp [(Real.sqrt_pos.2 hl').ne', (Real.sqrt_pos.2 hr').ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hs
          (mul_nonneg (div_nonneg (ha _ _) (Real.sqrt_nonneg _))
            (div_nonneg (hb _ _) (Real.sqrt_nonneg _)))
    _ = Real.sqrt R.maxLoadProduct * (∑ q ∈ R.changes, u q * v q) := by
      rw [mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
        (mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end InputRelation

/-- For injectively labelled Boolean words, a relation whose every edge differs in just one
coordinate has load product at most one. A changed bit determines the entire opposite word. -/
theorem boolean_max_load_product_le_one {X Y I : Type*} [Fintype I] [DecidableEq I] [DecidableEq X]
    [DecidableEq Y] (R : InputRelation X Y I Bool)
    (hX : Function.Injective R.leftWord) (hY : Function.Injective R.rightWord)
    (hOne : ∀ i x y, (x, y) ∈ R.edges → R.leftWord x i ≠ R.rightWord y i →
      ∀ j, j ≠ i → R.leftWord x j = R.rightWord y j) :
    R.maxLoadProduct ≤ 1 := by
  have uniqueOpposite (a b c : Bool) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
    cases a <;> cases b <;> cases c <;> simp_all
  have hl (i : I) (x : X) : R.leftLoad i x ≤ 1 := by
    apply Finset.card_le_one.mpr
    rintro ⟨j, l, r⟩ h₁ ⟨k, l', r'⟩ h₂
    have ⟨h₁, hi₁⟩ := mem_filter.mp h₁
    have ⟨h₂, hi₂⟩ := mem_filter.mp h₂
    change (j, l) = (i, x) at hi₁
    change (k, l') = (i, x) at hi₂
    obtain ⟨hj, hh₁⟩ := Prod.mk.inj hi₁
    obtain ⟨hk, hh₂⟩ := Prod.mk.inj hi₂
    subst j k l l'
    suffices r = r' by rw [this]
    apply hY
    funext p
    have ⟨e₁, d₁⟩ := mem_filter.mp h₁
    have ⟨e₂, d₂⟩ := mem_filter.mp h₂
    by_cases hp : p = i
    · subst p
      exact uniqueOpposite _ _ _ d₁ d₂
    · exact (hOne _ _ _ (mem_product.mp e₁).2 d₁ p hp).symm.trans
        (hOne _ _ _ (mem_product.mp e₂).2 d₂ p hp)
  have hr (i : I) (y : Y) : R.rightLoad i y ≤ 1 := by
    apply Finset.card_le_one.mpr
    rintro ⟨j, l, r⟩ h₁ ⟨k, l', r'⟩ h₂
    have ⟨h₁, hi₁⟩ := mem_filter.mp h₁
    have ⟨h₂, hi₂⟩ := mem_filter.mp h₂
    change (j, r) = (i, y) at hi₁
    change (k, r') = (i, y) at hi₂
    obtain ⟨hj, hh₁⟩ := Prod.mk.inj hi₁
    obtain ⟨hk, hh₂⟩ := Prod.mk.inj hi₂
    subst j k r r'
    suffices l = l' by rw [this]
    apply hX
    funext p
    have ⟨e₁, d₁⟩ := mem_filter.mp h₁
    have ⟨e₂, d₂⟩ := mem_filter.mp h₂
    by_cases hp : p = i
    · subst p
      exact uniqueOpposite _ _ _ (Ne.symm d₁) (Ne.symm d₂)
    · exact (hOne _ _ _ (mem_product.mp e₁).2 d₁ p hp).trans
        (hOne _ _ _ (mem_product.mp e₂).2 d₂ p hp).symm
  exact R.max_load_product_le fun i x y _ _ => Nat.mul_le_mul (hl i x) (hr i y)

end Qatlib.Concepts.AdversaryBounds.RelationBounds
