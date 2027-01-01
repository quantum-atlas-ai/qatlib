/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.RepeatSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cost permutation satisfying both conditions on page fifteen

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace RowWitness

open EndBand

variable {q : ℝ}

/-- Simultaneous transpositions of two disjoint lists. -/
def exchange (x : Bits 15) : Bits 15 :=
  if h : ∃ i, unitSite i = x then target h.choose
  else if h : ∃ i, target i = x then unitSite h.choose else x

/-- Place each weight-one string at its prescribed location. -/
theorem exchange_unit (i : Fin 15) : exchange (unitSite i) = target i := by
  have h : ∃ j, unitSite j = unitSite i := ⟨i,rfl⟩
  rw [exchange,dite_eq_left h]
  exact congrArg target (turn_injective (origin 15) h.choose_spec)

/-- Each target word traverses the same transposition in reverse. -/
theorem exchange_target (i : Fin 15) : exchange (target i) = unitSite i := by
  have he : ¬ ∃ j, unitSite j = target i := by
    rintro ⟨j,h⟩
    exact separated j i h
  have h : ∃ j, target j = target i := ⟨i,rfl⟩
  rw [exchange,dite_eq_right he,dite_eq_left h]
  exact congrArg unitSite (distinct h.choose_spec)

/-- Leave all other words in place. -/
theorem exchange_fixed (x : Bits 15) (hu : ∀ i, unitSite i ≠ x) (ht : ∀ i, target i ≠ x) :
    exchange x = x := by
  simp [exchange,show ¬ ∃ i, unitSite i = x from not_exists.mpr hu,
    show ¬ ∃ i, target i = x from not_exists.mpr ht]

/-- This assignment is an involution on the entire cube. -/
theorem involution : Function.Involutive exchange := by
  intro x
  by_cases hu : ∃ i, unitSite i = x
  · obtain ⟨i,rfl⟩ := hu
    rw [exchange_unit,exchange_target]
  by_cases ht : ∃ i, target i = x
  · obtain ⟨i,rfl⟩ := ht
    rw [exchange_target,exchange_unit]
  simp only [exchange_fixed x (not_exists.mp hu) (not_exists.mp ht)]

/-- A concrete permutation of all 32768 strings. -/
def witness : Equiv.Perm (Bits 15) :=
  ⟨exchange,exchange,involution,involution⟩

/-- The zero site is unchanged. -/
theorem fixed_zero : witness (origin 15) = origin 15 := by
  change exchange (origin 15) = origin 15
  apply exchange_fixed
  · exact fun i => turn_ne i _
  intro i hi
  exact (tag i).property (identify _ _ 0 0 fun k _ _ => congrFun hi k)

/-- The low sites after the permutation are precisely the repeated, nonzero words. -/
theorem low_iff (h : Cut q) (x : Bits 15) :
    lowSite witness q x ↔ ∃ i, target i = x := by
  rw [singleton_cost h]
  constructor
  · intro he
    obtain ⟨i,hi⟩ := unit_of_weight _ he
    exact ⟨i,(exchange_unit i).symm.trans (witness.symm_apply_eq.mp hi).symm⟩
  · rintro ⟨i,rfl⟩
    change weight (exchange _) = _
    rw [exchange_target,unitSite,turn_origin]

/-- No two low sites are adjacent. -/
theorem isolated (h : Cut q) (x : Bits 15) (i : Fin 15)
    (hx : lowSite witness q x) : ¬lowSite witness q (turn i x) := by
  obtain ⟨a,rfl⟩ := (low_iff h _).mp hx
  intro he
  obtain ⟨b,hb⟩ := (low_iff h _).mp he
  have e : b = a := tag.injective (Subtype.ext (identify _ _ i i fun k hk _ =>
    show target b k = target a k by simp [hb,turn,hk]))
  exact turn_ne i _ (hb.symm.trans (congrArg target e))

/-- There is at most one low neighbor of any string. -/
theorem sparse (h : Cut q) (x : Bits 15) (i j : Fin 15)
    (hi : lowSite witness q (turn i x)) (hj : lowSite witness q (turn j x)) :
    i = j := by
  obtain ⟨a,ha⟩ := (low_iff h _).mp hi
  obtain ⟨b,hb⟩ := (low_iff h _).mp hj
  have e : a = b := tag.injective (Subtype.ext (identify _ _ i j fun k hki hkj =>
    show target a k = target b k by simp [ha,hb,turn,hki,hkj]))
  exact turn_injective x (ha.symm.trans ((congrArg target e).trans hb))

end RowWitness

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
