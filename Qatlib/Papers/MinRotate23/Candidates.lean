/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Strings.CyclicWords.Comparison
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Candidate comparison and error accounting for minimum rotation

In [WangYing23], a uniquely smallest cyclic prefix is sufficient to read off
the smallest rotation. More generally, a candidate set retaining a global
minimum can be searched with the full comparator. This file checks that
transfer, the finite error sum for the stages, and the two leading balanced
costs in Theorem 5.2. The exclusion rule, deterministic sampling, and the
coherent minimum-finding backend of the
[locked paper](https://arxiv.org/pdf/2012.09376v3) are separate inputs.
-/

open scoped BigOperators Classical
open Qatlib.Foundations.CyclicWords.Comparison

namespace Qatlib.Papers.MinRotate23.Candidates

variable {α : Type*} {n : ℕ} [LinearOrder α]

/-- An offset is a solution if it precedes every offset in the source order, ties included. -/
def IsMinimumRotation (word : Fin n → α) (i : Fin n) : Prop := ∀ j, Preferred word i j

/-- A strict comparison of shorter cyclic prefixes is a strict comparison of full rotations. -/
theorem prefix_less_rotation (word : Fin n → α) (i j : Fin n) {B : ℕ} (hB : B ≤ n)
    (h : LexLess (cyclicPrefix word i B) (cyclicPrefix word j B)) :
    LexLess (rotation word i) (rotation word j) := by
  obtain ⟨k, hagree, hless⟩ := h
  refine ⟨⟨k.val, k.isLt.trans_le hB⟩, ?_, hless⟩
  intro p hp
  exact hagree ⟨p.val, hp.trans k.isLt⟩ hp

/-- A strict smallest truncated prefix gives the exact minimum rotation. -/
theorem uniquely_smallest_prefix (word : Fin n → α) (i : Fin n) {B : ℕ} (hB : B ≤ n)
    (h : ∀ j, j ≠ i → LexLess (cyclicPrefix word i B) (cyclicPrefix word j B)) :
    IsMinimumRotation word i := by
  intro j
  by_cases he : j = i
  · subst j
    exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl (prefix_less_rotation word i j hB (h j he))

/-- Two mutually preferred offsets coincide because any equal strings use the same tie rule. -/
theorem preferred_antisymm {word : Fin n → α} {i j : Fin n}
    (hij : Preferred word i j) (hji : Preferred word j i) : i = j := by
  have harm {a b : Fin n → α} (hab : LexLess a b) (hba : LexLess b a) : False := by
    obtain ⟨x, hx, hxy⟩ := hab
    obtain ⟨y, hy, hyx⟩ := hba
    rcases lt_trichotomy x y with hlt | he | hgt
    · exact (ne_of_gt hxy) (hy x hlt)
    · rw [he] at hxy
      exact lt_asymm hxy hyx
    · exact (ne_of_gt hyx) (hx y hgt)
  rcases hij with hlt | ⟨he, hle⟩ <;> rcases hji with hgt | ⟨he', hge⟩
  · exact (harm hlt hgt).elim
  · obtain ⟨p, _, hp⟩ := hlt
    rw [he'] at hp
    exact (lt_irrefl _ hp).elim
  · obtain ⟨p, _, hp⟩ := hgt
    rw [he] at hp
    exact (lt_irrefl _ hp).elim
  · exact le_antisymm hle hge

/-- A candidate minimum is the global answer if the candidate set contains the answer. -/
theorem candidate_minimum (word : Fin n → α) (candidates : Finset (Fin n)) (i j : Fin n)
    (hj : j ∈ candidates) (hglobal : IsMinimumRotation word j)
    (hlocal : ∀ k ∈ candidates, Preferred word i k) : IsMinimumRotation word i := by
  rw [preferred_antisymm (hlocal j hj) (hglobal i)]
  exact hglobal

/-- Mass of an error event on a finite space of executions. -/
noncomputable def errorMass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (bad : Ω → Prop) : ℝ :=
  ∑ ω, if bad ω then p ω else 0

/-- The mass of a failure in any stage is bounded by the sum of stage failure masses. -/
theorem stage_error_le_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (bad : I → Ω → Prop) :
    errorMass p (fun ω => ∃ i, bad i ω) ≤ ∑ i, errorMass p (bad i) := by
  classical
  unfold errorMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  dsimp only
  by_cases h : ∃ i, bad i ω
  · simp only [h, ite_true]
    obtain ⟨i, hi⟩ := h
    have hsingle := Finset.single_le_sum
      (s := Finset.univ) (f := fun j => if bad j ω then p ω else 0)
      (fun j _ => by split_ifs <;> simp [hp ω]) (Finset.mem_univ i)
    simpa [hi] using hsingle
  · simp only [h, ite_false]
    apply Finset.sum_nonneg
    intro i _
    simp [show ¬bad i ω from fun hi => h ⟨i, hi⟩]

/-- When the window length is the square root of `n`, the two leading query
terms of Theorem 5.2 are each `B * sqrt B`. -/
theorem balanced_leading_terms (B : ℝ) (hB : 0 < B) :
    Real.sqrt (B ^ 2) * Real.sqrt B + Real.sqrt (B ^ 2 / B) * Real.sqrt (B ^ 2) =
      2 * (B * Real.sqrt B) := by
  have hdiv : B ^ 2 / B = B := (div_eq_iff (ne_of_gt hB)).mpr (pow_two B)
  rw [hdiv, Real.sqrt_sq hB.le]
  ring

end Qatlib.Papers.MinRotate23.Candidates
