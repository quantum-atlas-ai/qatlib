/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Counterexample.Multiplexer
import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Adaptive collisions between genuine leading terms in Appendix A

A block of D distinct multiplexers shares a selector and one data
bit. The private bit identifies each clause. Other triples are
disjoint, so m may be much larger than D³.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Collision

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Walsh

/-- Selectors and left data bits are paired by the first address.
Each right data bit has its own private address. -/
abbrev Site (m : ℕ) := (Bool × Option (Fin m)) ⊕ Fin m

variable {m D : ℕ}

/-- A shared address within the first block of D labels. -/
def key (D : ℕ) (i : Fin m) := if i.val < D then none else some i

/-- The selector or left data input. -/
def input (D : ℕ) (i : Fin m) (b : Bool) : Site m := Sum.inl (b,key D i)

/-- The three addresses of the i-th table. -/
def scope (D : ℕ) (i : Fin m) : Finset (Site m) :=
  {input D i false,input D i true,Sum.inr i}

/-- Independent fair complement choices for all the multiplexers. -/
def family (D : ℕ) (hm : 0 < m) : CSPFamily (Site m) Bool where
  m := m
  hm := hm
  scope := scope D
  pred i := Adaptive.predicate (input D i false) (input D i true) (Sum.inr i)
  pred_scope _ _ := rfl
  law := uniformBool

/-- Select the positive leading coefficient on each sampled table. -/
def chosen (D : ℕ) (i : Fin m) :=
  Adaptive.pick (input D i false) (input D i true) (Sum.inr i)

/-- The scopes remain distinct even when their selected terms agree. -/
theorem distinct (D m : ℕ) : Function.Injective (scope (m := m) D) := by
  intro i j h
  have hi : Sum.inr i ∈ scope D j := by rw [← h];simp [scope]
  simpa [scope,input] using hi

variable (hm : 0 < m)

/-- Typicality is a property of the original clause draws. -/
theorem typical (D : ℕ) : (family D hm).Typical :=
  fun i => Adaptive.typical (input D i false) (input D i true) _

/-- Both shared sites have exactly D incidences. -/
theorem attained (hd : D ≤ m) (b : Bool) :
    (Finset.univ.filter fun i => Sum.inl (b,none) ∈ (family D hm).scope i).card = D := by
  change (Finset.univ.filter fun i : Fin m => Sum.inl (b,none) ∈ scope D i).card = D
  have h (i : Fin m) : Sum.inl (b,none) ∈ scope D i ↔ i.val < D := by
    cases b <;> by_cases hi : i.val < D <;> simp [scope,input,key,hi]
  simp only [h,Fin.card_filter_val_lt,min_eq_right hd]

/-- All other sites have at most one incidence. -/
theorem degree (hD : 0 < D) (hd : D ≤ m) : (family D hm).BoundedDegree D := by
  intro v
  change (Finset.univ.filter fun i : Fin m => v ∈ scope D i).card ≤ D
  rcases v with ⟨b,_|i⟩|i
  · exact (attained hm hd b).le
  · have h (j : Fin m) (hj : Sum.inl (b,some i) ∈ scope D j) : i = j := by
      cases b <;> by_cases hh : j.val < D <;> simp [scope,input,key,hh] at hj <;> exact hj
    exact le_trans (Finset.card_le_one.mpr fun j hj k hk =>
      (h j (Finset.mem_filter.mp hj).2).symm.trans (h k (Finset.mem_filter.mp hk).2)) hD
  · have h (j : Fin m) (hj : Sum.inr i ∈ scope D j) : i = j := by simpa [scope,input] using hj
    exact le_trans (Finset.card_le_one.mpr fun j hj k hk =>
      (h j (Finset.mem_filter.mp hj).2).symm.trans (h k (Finset.mem_filter.mp hk).2)) hD

/-- The selection is a proper maximal support and the original
full-scope coefficient vanishes. -/
theorem maximal (D : ℕ) (i : Fin m) (p : Bool) :
    let q := (family D hm).pred i p
    q.scope.card = 3 ∧ coeff q.val q.scope = 0 ∧
    chosen D i p ⊆ q.scope ∧ (chosen D i p).card = 2 ∧
    coeff q.val (chosen D i p) = 1/4 ∧
    ∀ S, coeff q.val S ≠ 0 → S.card ≤ (chosen D i p).card := by
  intro q
  have h : (chosen D i p).card = 2 := by cases p <;> simp [chosen,Adaptive.pick,input]
  have hz := Adaptive.full_zero (input D i false) (input D i true) (Sum.inr i)
    (by simp [input]) (by simp [input]) (by simp [input]) p
  have he := Adaptive.positive (input D i false) (input D i true) (Sum.inr i)
    (by simp [input]) (by simp [input]) (by simp [input]) p
  refine ⟨by simp [q,family,Adaptive.predicate,input],hz,?_,h,he,?_⟩
  · cases p <;> simp [q,family,Adaptive.predicate,chosen,Adaptive.pick]
  · intro S hS
    rw [h]
    by_contra! hc
    exact hS (Adaptive.high_zero (input D i false) (input D i true) (Sum.inr i)
      (by simp [input]) (by simp [input]) p hc)

end Qatlib.Papers.QAOACSP16.MainResults.Collision
