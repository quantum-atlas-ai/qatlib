/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Counterexample.Multiplexer

@[expose] public section

/-!
# Typical instances with sign-dependent maximal support selection

A star of D three-bit scopes with disjoint private inputs fixes
the degree exactly. The remaining scopes are disjoint triples,
so the instance can be arbitrarily large at that degree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Adaptive

open PredicateFour.CSPModel PredicateFour.Typicality PredicateFour.CSPFamily
open Walsh

/-- A selector per triple, shared only within the star. Each
triple has its own two data bits. -/
abbrev Site (m : ℕ) := Option (Fin m) ⊕ (Fin m × Bool)

variable {m D : ℕ}

/-- The first D clauses share a single selector. -/
def center (D : ℕ) (i : Fin m) : Site m :=
  Sum.inl (if i.val < D then none else some i)

/-- Three separately addressed inputs per multiplexer. -/
def triple (D : ℕ) (i : Fin m) : Finset (Site m) :=
  {center D i,Sum.inr (i,false),Sum.inr (i,true)}

/-- Independently complemented multiplexers. -/
def family (D : ℕ) (hm : 0 < m) : CSPFamily (Site m) Bool where
  m := m
  hm := hm
  scope := triple D
  pred i := predicate (center D i) (Sum.inr (i,false)) (Sum.inr (i,true))
  pred_scope _ _ := rfl
  law := uniformBool

/-- A legal resolution of each tie based on the sampled table. -/
def chosen (D : ℕ) (i : Fin m) :=
  pick (center D i) (Sum.inr (i,false)) (Sum.inr (i,true))

/-- The right private bit for the selected pair can be recovered. -/
theorem chosen_eq (D : ℕ) (i : Fin m) (p : Bool) :
    chosen D i p = {center D i,Sum.inr (i,!p)} := by cases p <;> rfl

/-- Every sampled choice gives distinct supports. -/
theorem distinct (D : ℕ) (ω : Fin m → Bool) :
    Function.Injective fun i => chosen D i (ω i) := by
  intro i j h
  change chosen D i (ω i) = chosen D j (ω j) at h
  have hi : Sum.inr (i,!(ω i)) ∈ chosen D j (ω j) := by
    rw [← h,chosen_eq]
    simp
  simp [chosen_eq,center] at hi
  exact hi.1

/-- The untruncated scopes are distinct as well. -/
theorem scopes (D m : ℕ) : Function.Injective (triple (m := m) D) := by
  intro i j h
  have hi : Sum.inr (i,false) ∈ triple D j := by rw [← h];simp [triple]
  simpa [triple,center] using hi

variable (hm : 0 < m)

/-- Independent complementing gives typicality. -/
theorem law (D : ℕ) : (family D hm).Typical :=
  fun i => typical (center D i) _ _

/-- Exact degree D at the common selector. -/
theorem attained (hd : D ≤ m) :
    (Finset.univ.filter fun i => Sum.inl none ∈ (family D hm).scope i).card = D := by
  change (Finset.univ.filter fun i : Fin m => Sum.inl none ∈ triple D i).card = D
  have h (i : Fin m) : Sum.inl none ∈ triple D i ↔ i.val < D := by
    by_cases hi : i.val < D <;> simp [triple,center,hi]
  simp only [h,Fin.card_filter_val_lt,min_eq_right hd]

/-- No site has degree larger than D. -/
theorem degree (hD : 0 < D) (hd : D ≤ m) : (family D hm).BoundedDegree D := by
  intro v
  change (Finset.univ.filter fun i : Fin m => v ∈ triple D i).card ≤ D
  rcases v with (_|i)|⟨i,b⟩
  · exact (attained hm hd).le
  · have h (j : Fin m) (hj : Sum.inl (some i) ∈ triple D j) : i = j := by
      by_cases hh : j.val < D <;> simp [triple,center,hh] at hj
      exact hj
    exact le_trans (Finset.card_le_one.mpr fun j hj k hk =>
      (h j (Finset.mem_filter.mp hj).2).symm.trans (h k (Finset.mem_filter.mp hk).2)) hD
  · have h (j : Fin m) (hj : Sum.inr (i,b) ∈ triple D j) : i = j := by
      cases b <;> simpa [triple,center] using hj
    exact le_trans (Finset.card_le_one.mpr fun j hj k hk =>
      (h j (Finset.mem_filter.mp hj).2).symm.trans (h k (Finset.mem_filter.mp hk).2)) hD

/-- A three-variable clause with a vanishing top coefficient, a
genuinely maximal proper support and a positive selected coefficient. -/
theorem maximal (D : ℕ) (i : Fin m) (p : Bool) :
    let q := (family D hm).pred i p
    q.scope.card = 3 ∧ coeff q.val q.scope = 0 ∧
    chosen D i p ⊆ q.scope ∧ (chosen D i p).card = 2 ∧
    coeff q.val (chosen D i p) = 1/4 ∧
    ∀ S, coeff q.val S ≠ 0 → S.card ≤ (chosen D i p).card := by
  intro q
  have h : (chosen D i p).card = 2 := by simp [chosen_eq,center]
  have hz := full_zero (center D i) (Sum.inr (i,false)) (Sum.inr (i,true))
    (by simp [center]) (by simp [center]) (by simp) p
  have he := positive (center D i) (Sum.inr (i,false)) (Sum.inr (i,true))
    (by simp [center]) (by simp [center]) (by simp) p
  refine ⟨by simp [q,family,predicate,center],hz,?_,h,he,?_⟩
  · cases p <;> simp [q,family,predicate,chosen_eq]
  · intro S hS
    rw [h]
    by_contra! hc
    exact hS (high_zero (center D i) (Sum.inr (i,false)) (Sum.inr (i,true))
      (by simp [center]) (by simp [center]) p hc)

end Qatlib.Papers.QAOACSP16.MainResults.Adaptive
