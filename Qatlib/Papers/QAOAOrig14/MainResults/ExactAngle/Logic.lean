/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Elimination
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Finite decision tables for output codes

After projection, each fixed family of answer codes admits one sign table.
This is a fixed-parameter existence theorem. It makes no uniform time claim
for constructing the table as the number of parameters grows.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

open Polynomial Set
open scoped Classical

variable {R : Type} [CommRing R] {P Q : (R →+* ℝ) → Prop}

/-- An ordinary three-way comparison against zero. -/
def direction (x : ℝ) : Ordering := if x < 0 then .lt else if 0 < x then .gt else .eq

/-- All the real information retained by the sign record. -/
theorem direction_eq {x y : ℝ} : direction x = direction y ↔ Same x y := by
  unfold direction Same
  split_ifs <;> simp_all <;> grind

namespace Decided

/-- One sign query decides any predicate constant on the three sign classes. -/
theorem test (a : R) (f : ℝ → Prop) (hf : ∀ x y, Same x y → (f x ↔ f y)) :
    Decided fun u : R →+* ℝ => f (u a) :=
  ⟨{a}, fun _ _ h => hf _ _ (h _ (Finset.mem_singleton_self _))⟩

/-- Testing the difference decides equality. -/
theorem equal (a b : R) : Decided fun u : R →+* ℝ => u a = u b := by
  refine ⟨{a-b}, fun u v h => ?_⟩
  simpa only [map_sub, sub_eq_zero] using (h _ (Finset.mem_singleton_self _)).eq_zero

/-- Testing the difference decides weak order. -/
theorem le (a b : R) : Decided fun u : R →+* ℝ => u a ≤ u b := by
  refine ⟨{a-b}, fun u v h => ?_⟩
  simpa only [map_sub, sub_pos, not_lt] using not_congr (h _ (Finset.mem_singleton_self _)).2

/-- Compare one sign with a prescribed output symbol. -/
theorem sign (a : R) (d : Ordering) : Decided fun u : R →+* ℝ => direction (u a) = d :=
  test a (fun x => direction x = d) fun _ _ h =>
    by rw [direction_eq.mpr h]

/-- Replace a decision predicate by a pointwise equivalent one. -/
theorem congr (h : Decided P) (e : ∀ u, P u ↔ Q u) : Decided Q := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t, fun u v k => (e u).symm.trans ((ht _ _ k).trans (e v))⟩

/-- Complement a sign decision. -/
theorem neg (h : Decided P) : Decided fun u => ¬ P u := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t, fun u v k => not_congr (ht _ _ k)⟩

/-- Combine two lists of tests to decide a conjunction. -/
theorem and (h : Decided P) (g : Decided Q) : Decided fun u => P u ∧ Q u := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := g
  exact ⟨s ∪ t, fun _ _ k => and_congr (hs _ _ (k.restrict Finset.subset_union_left))
    (ht _ _ (k.restrict Finset.subset_union_right))⟩

/-- Finite sign decisions are closed under implication. -/
theorem implies (h : Decided P) (g : Decided Q) : Decided fun u => P u → Q u := by
  exact (h.and g.neg).neg.congr fun u => by simp

/-- A finite family of predicates can share one sign list. -/
theorem all {ι : Type} [Fintype ι] {A : ι → (R →+* ℝ) → Prop} (h : ∀ i, Decided (A i)) :
    Decided fun u => ∀ i, A i u := by
  unfold Decided at h
  choose t ht using h
  refine ⟨Finset.univ.biUnion t, fun u v e => forall_congr' fun i => ht i u v ?_⟩
  exact e.restrict fun r hr => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hr⟩

/-- Eliminate a universal quantifier on the closed unit interval. -/
theorem forall_unit {A : (R[X] →+* ℝ) → Prop} (h : Decided A) :
    Decided (fun u : R →+* ℝ => ∀ x ∈ Icc (0 : ℝ) 1, A (eval₂RingHom u x)) :=
  h.neg.exists_unit.neg.congr fun _ => by simp

end Decided

/-- The entire word observed by a fixed finite sign table. -/
def observations (t : Finset R) (u : R →+* ℝ) : ↥t → Ordering :=
  fun i => direction (u i.val)

/-- A single finite lookup table suffices for all specializations. Its
only input is the vector of signs. No real root or optimizer is supplied. -/
theorem lookup {ι : Type} [Fintype ι] [Nonempty ι] {A : ι → (R →+* ℝ) → Prop}
    (h : ∀ i, Decided (A i)) :
    ∃ (t : Finset R) (read : (↥t → Ordering) → ι), ∀ u : R →+* ℝ,
      (∃ i, A i u) → A (read (observations t u)) u := by
  unfold Decided at h
  choose s hs using h
  let t := Finset.univ.biUnion s
  have key (w : ↥t → Ordering) :
      ∃ i, ∀ u, observations t u = w → (∃ j, A j u) → A i u := by
    by_cases hw : ∃ v i, observations t v = w ∧ A i v
    · obtain ⟨v,i,hv,e⟩ := hw
      refine ⟨i, fun u hu _ => (hs i v u ?_).mp e⟩
      intro r hr
      have hm : r ∈ t := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hr⟩
      exact direction_eq.mp (congrFun (hv.trans hu.symm) ⟨r,hm⟩)
    refine ⟨Classical.arbitrary ι, ?_⟩
    rintro u hu ⟨j,hj⟩
    exact (hw ⟨u,j,hu,hj⟩).elim
  choose read hr using key
  exact ⟨t, read, fun u => hr (observations t u) u rfl⟩

end Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
