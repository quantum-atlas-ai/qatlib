/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

/-!
# Additive subset sums on Johnson vertices

A vertex stores a fixed-size subset and the sum of its generator values.
Replacing one index preserves the size and updates the sum with two additive
operations. The zero and a generator outside a proper subgroup give a matching
on vertices. At least one endpoint of every matched pair escapes each coset.
-/

@[expose] public section

namespace Qatlib.Concepts.SubsetSumQuery.Exchange

open scoped BigOperators Classical

variable {R : Type*} [AddCommGroup R]

/-- The size-`l` subsets of the generator index set. -/
def vertices (k l : ℕ) : Finset (Finset (Fin k)) := Finset.univ.powersetCard l

/-- The cached additive sum. -/
def value {k : ℕ} (gen : Fin k → R) (u : Finset (Fin k)) : R := ∑ i ∈ u, gen i

/-- Delete one index and insert its replacement. -/
def exchange {k : ℕ} (u : Finset (Fin k)) (i j : Fin k) : Finset (Fin k) :=
  insert j (u.erase i)

/-- An admissible exchange preserves the size and computes the new cached sum
using the inverse of one addition and one forward addition. -/
theorem exchange_value {k : ℕ} (gen : Fin k → R) (u : Finset (Fin k))
    {i j : Fin k} (hi : i ∈ u) (hj : j ∉ u) :
    (exchange u i j).card = u.card ∧ value gen (exchange u i j) = value gen u - gen i + gen j := by
  have hh : j ∉ u.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  have hsum := Finset.sum_erase_add u gen hi
  constructor
  · simpa [exchange, Finset.card_insert_of_notMem hh, Finset.card_erase_of_mem hi]
      using Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)
  · simp only [value, exchange, Finset.sum_insert hh]
    rw [← hsum]
    abel

/-- The side of the matching that contains the zero index and omits the outside
index. -/
def oriented {k : ℕ} (l : ℕ) (i j : Fin k) : Finset (Finset (Fin k)) :=
  (vertices k l).filter (fun u => i ∈ u ∧ j ∉ u)

/-- One oriented side has exactly one choice for each `(l-1)`-subset of the
remaining `k-2` indices. -/
theorem oriented_card {k l : ℕ} {i j : Fin k} (hij : i ≠ j) (hl : 0 < l) :
    (oriented l i j).card = (k - 2).choose (l - 1) := by
  have hi : i ∈ Finset.univ.erase j := by simp [hij]
  have heq : oriented l i j =
      ((Finset.univ.erase j).powersetCard l).filter (fun u => ({i} : Finset (Fin k)) ⊆ u) := by
    ext u
    simp only [oriented, vertices, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨hs, hin, hout⟩
      exact ⟨⟨(Finset.subset_erase).mpr ⟨Finset.subset_univ _, hout⟩, hs⟩, hin⟩
    · rintro ⟨⟨hs, hcard⟩, hin⟩
      exact ⟨hcard, hin, fun hj => Finset.notMem_erase _ _ (hs hj)⟩
  rw [heq, Finset.card_filter_powersetCard_subset {i} _ l
    (Finset.singleton_subset_iff.mpr hi) (by simpa using Nat.succ_le_of_lt hl),
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton, Nat.sub_sub]

/-- An exchange can be reversed using the original two indices. -/
theorem exchange_reverse {k : ℕ} (u : Finset (Fin k)) {i j : Fin k}
    (hi : i ∈ u) (hj : j ∉ u) : exchange (exchange u i j) j i = u := by
  rw [exchange, exchange, Finset.erase_insert (fun h => hj (Finset.mem_of_mem_erase h)),
    Finset.insert_erase hi]

/-- A coset misses at least one endpoint of every zero/outside matching edge.
Choosing the escaping endpoint gives an injection into the escaping vertices. -/
theorem coset_escape_card {k l : ℕ} (gen : Fin k → R) (H : AddSubgroup R) (pivot : R)
    {i j : Fin k} (hi : gen i = 0) (hj : gen j ∉ H) :
    (oriented l i j).card ≤
      ((vertices k l).filter (fun u => value gen u - pivot ∉ H)).card := by
  classical
  let pick (u : Finset (Fin k)) :=
    if value gen u - pivot ∈ H then exchange u i j else u
  apply Finset.card_le_card_of_injOn pick
  · intro u hu
    obtain ⟨huv, hui, huj⟩ := Finset.mem_filter.mp hu
    have hul := (Finset.mem_powersetCard.mp huv).2
    by_cases h : value gen u - pivot ∈ H
    · have ⟨hc, hv⟩ := exchange_value gen u hui huj
      have hescape : value gen (exchange u i j) - pivot ∉ H := by
        intro hb
        apply hj
        have hd := H.sub_mem hb h
        rw [hv, hi, sub_zero] at hd
        convert hd using 1
        abel
      change pick u ∈ _
      rw [show pick u = exchange u i j by simp [pick, h]]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc.trans hul⟩, hescape⟩
    · change pick u ∈ _
      rw [show pick u = u by simp [pick, h]]
      exact Finset.mem_filter.mpr ⟨huv, h⟩
  · intro u hu v hv he
    obtain ⟨_, hui, huj⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, hvi, hvj⟩ := Finset.mem_filter.mp hv
    have hjx (a : Finset (Fin k)) : j ∈ exchange a i j := by simp [exchange]
    by_cases h₁ : value gen u - pivot ∈ H <;> by_cases h₂ : value gen v - pivot ∈ H
    · simp only [pick, ite_eq_left h₁, ite_eq_left h₂] at he
      simpa only [exchange_reverse u hui huj, exchange_reverse v hvi hvj] using
        congrArg (fun a => exchange a j i) he
    · simp only [pick, ite_eq_left h₁, ite_eq_right h₂] at he
      exact (hvj (he ▸ hjx u)).elim
    · simp only [pick, ite_eq_right h₁, ite_eq_left h₂] at he
      exact (huj (he.symm ▸ hjx v)).elim
    · simpa only [pick, ite_eq_right h₁, ite_eq_right h₂] using he

/-- The oriented matching fraction in the form used by the walk bound. -/
theorem matching_fraction {k l : ℕ} (hl : 0 < l) (hk : l < k) :
    ((k - 2).choose (l - 1) : ℝ) / (k.choose l : ℝ) =
      (l : ℝ) * ((k : ℝ) - l) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hl₁ : l - 1 + 1 = l := by omega
  have hk₁ : k - 1 + 1 = k := by omega
  have hk₂ : k - 2 + 1 = k - 1 := by omega
  have hc₁ := Nat.add_one_mul_choose_eq (k - 1) (l - 1)
  have hc₂ := Nat.choose_mul_succ_eq (k - 2) (l - 1)
  rw [hk₁, hl₁] at hc₁
  rw [hk₂, show k - 1 - (l - 1) = k - l by omega] at hc₂
  have he :
      (k - 2).choose (l - 1) * (k * (k - 1)) = k.choose l * (l * (k - l)) := by
    calc
      _ = k * ((k - 2).choose (l - 1) * (k - 1)) := by ac_rfl
      _ = (k * (k - 1).choose (l - 1)) * (k - l) := by rw [hc₂, mul_assoc]
      _ = _ := by rw [hc₁, mul_assoc]
  apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hk.le).ne') ?_).2
  · have he' : ((k - 2).choose (l - 1) : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) =
        (k.choose l : ℝ) * ((l : ℝ) * ((k - l : ℕ) : ℝ)) := by exact_mod_cast he
    simpa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hk.le, mul_comm (k.choose l : ℝ)] using he'
  · have h : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    exact mul_ne_zero (ne_of_gt (zero_lt_one.trans h)) (sub_pos.mpr h).ne'

end Qatlib.Concepts.SubsetSumQuery.Exchange
