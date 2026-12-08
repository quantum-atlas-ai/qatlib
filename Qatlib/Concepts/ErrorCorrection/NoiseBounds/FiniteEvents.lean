/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite probability spaces

A finite sample space is a type `α` with a weight `w : α → ℝ` satisfying
`0 ≤ w i` and `∑ i, w i = 1`.  `probOf w E` is the weight of an event
`E : Finset (Fin N)`.

This file proves nonnegativity, the upper bound by one, empty/full events, the
two- and three-event union bounds, normalization of product weights, and the
product-event independence identity.  It is only finite probability: there is
no measure theory, countable additivity, or continuous probability here.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Concepts.ErrorCorrection.NoiseBounds.FiniteEvents

/-- A nonnegative weight with total mass one on a finite type. -/
def isWeight {α : Type*} [Fintype α] (w : α → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1

/-- Probability of a finite event. -/
def probOf {α : Type*} [Fintype α] (w : α → ℝ) (E : Finset α) : ℝ :=
  ∑ i ∈ E, w i

/-- Every event has nonnegative weight. -/
lemma probOf_nonneg {α : Type*} [Fintype α] {w : α → ℝ} (hw : isWeight w)
    (E : Finset α) : 0 ≤ probOf w E := by
  unfold probOf
  exact Finset.sum_nonneg (fun i _ => hw.1 i)

/-- Every event has weight at most one. -/
lemma probOf_le_one {α : Type*} [Fintype α] {w : α → ℝ} (hw : isWeight w)
    (E : Finset α) : probOf w E ≤ 1 := by
  unfold probOf
  calc
    (∑ i ∈ E, w i) ≤ ∑ i, w i := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
        (fun i _ _ => hw.1 i)
    _ = 1 := hw.2

/-- The empty event has weight zero. -/
lemma probOf_empty {α : Type*} [Fintype α] (w : α → ℝ) : probOf w ∅ = 0 := by
  simp [probOf]

/-- The full sample space has weight one. -/
lemma probOf_univ {α : Type*} [Fintype α] {w : α → ℝ} (hw : isWeight w) :
    probOf w (Finset.univ : Finset α) = 1 := by
  simpa [probOf] using hw.2

/-- Two-event union bound, using inclusion-exclusion and nonnegativity. -/
theorem probOf_union_le_add {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw : isWeight w) (A B : Finset α) :
    probOf w (A ∪ B) ≤ probOf w A + probOf w B := by
  have hinc := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have hnonneg : 0 ≤ probOf w (A ∩ B) := probOf_nonneg hw _
  unfold probOf at hinc hnonneg ⊢
  nlinarith

/-- Three-event union bound. -/
theorem probOf_union_three_le_add {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw : isWeight w) (A B C : Finset α) :
    probOf w (A ∪ B ∪ C) ≤ probOf w A + probOf w B + probOf w C := by
  calc
    probOf w (A ∪ B ∪ C) ≤ probOf w (A ∪ B) + probOf w C :=
      probOf_union_le_add hw (A ∪ B) C
    _ ≤ (probOf w A + probOf w B) + probOf w C := by
      nlinarith [probOf_union_le_add hw A B]
    _ = probOf w A + probOf w B + probOf w C := by ring

/-- Product weight on the product sample space. -/
def prodWeight {α β : Type*} (w : α → ℝ) (v : β → ℝ) :
    α × β → ℝ :=
  fun p => w p.1 * v p.2

/-- The product of two probability weights is normalized and nonnegative. -/
lemma isWeight_prod {α β : Type*} [Fintype α] [Fintype β]
    {w : α → ℝ} {v : β → ℝ}
    (hw : isWeight w) (hv : isWeight v) : isWeight (prodWeight w v) := by
  constructor
  · intro p
    exact mul_nonneg (hw.1 p.1) (hv.1 p.2)
  · calc
      (∑ p : α × β, prodWeight w v p)
          = ∑ i : α, ∑ j : β, w i * v j := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
        simp [prodWeight]
      _ = (∑ i : α, w i) * (∑ j : β, v j) := by
        rw [Finset.sum_mul_sum]
      _ = 1 := by rw [hw.2, hv.2, mul_one]

/-- Product events are independent for product weights. -/
theorem probOf_prod {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (w : α → ℝ) (v : β → ℝ)
    (A : Finset α) (B : Finset β) :
    probOf (prodWeight w v) (A ×ˢ B) = probOf w A * probOf v B := by
  unfold probOf prodWeight
  rw [Finset.sum_product]
  rw [Finset.sum_mul_sum]

/-- Probability of a complement event. -/
lemma probOf_compl {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw : isWeight w) (S : Finset α) :
    probOf w ((Finset.univ : Finset α) \ S) = 1 - probOf w S := by
  have h := Finset.sum_sdiff (s₁ := S) (s₂ := (Finset.univ : Finset α))
    (f := w) (Finset.subset_univ S)
  unfold probOf at h ⊢
  rw [hw.2] at h
  linarith

end Qatlib.Concepts.ErrorCorrection.NoiseBounds.FiniteEvents
