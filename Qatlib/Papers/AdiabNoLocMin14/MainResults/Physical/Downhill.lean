/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Funnel
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unique downhill direction and linear descent on the caterpillar

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ}


namespace Caterpillar

/-- Steepest descent with the minimizer made absorbing. -/
def parent : Tree k → Tree k
  | .inl _ => apex
  | .inr (s,none) => beam s 0
  | .inr (s,some (i,none)) => inward s i
  | .inr (s,some (i,some _)) => beam s i

/-- Remaining number of steps to the bottom of the funnel. -/
def height : Tree k → ℕ
  | .inl none => 0
  | .inl (some _) => 1
  | .inr (_,none) => k+2
  | .inr (_,some (i,none)) => k+1-i.val
  | .inr (_,some (i,some _)) => k+2-i.val

/-- Every nonterminal move traverses an edge and strictly decreases the potential. -/
theorem step (x : Tree k) (h : x ≠ apex) :
    (graph k).Adj x (parent x) ∧ cost (parent x) < cost x := by
  change parent x ∈ neighbors x ∧ _
  induction x using sites with
  | center => exact (h rfl).elim
  | inner b =>
    rw [parent,neighbors,cost,cost,valley_base]
    norm_num
  | ends s =>
    rw [parent,neighbors,cost,cost]
    exact ⟨Finset.mem_singleton_self _,valley_neg _ _⟩
  | spine s i =>
    rw [parent,neighbors]
    exact ⟨by simp,inner_cost s i⟩
  | leaves s i b =>
    rw [parent,neighbors,cost]
    exact ⟨Finset.mem_singleton_self _,(valley_neg _ _).trans (leaf_pos _ _ _)⟩

/-- Strict descent supplies all three assertions about the global funnel. -/
theorem descent (k : ℕ) : Descent (graph k) cost apex :=
  fun x h => ⟨parent x,step x h⟩

/-- Single basin, a connected graph, and no other weak local minimum. -/
theorem funnel (k : ℕ) :
    (graph k).Connected ∧ IsSingleBasin (graph k) cost ∧
      ∀ x, (∀ y, (graph k).Adj x y → cost x ≤ cost y) ↔ x = apex :=
  ⟨(descent k).connected,(descent k).basin,(descent k).only⟩

/-- Among all neighbors of a site, even non-increasing moves must follow the parent.
In particular there is no connected plateau of equal costs. -/
theorem downhill {x y : Tree k} (ha : (graph k).Adj x y) (hle : cost y ≤ cost x) :
    y = parent x ∧ cost y < cost x := by
  change y ∈ neighbors x at ha
  have hc : x ≠ apex := by
    rintro rfl
    simp only [neighbors,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · have h := inner_cost false (Fin.last k)
      rw [inward_last] at h
      exact h.not_ge hle
    · have h := inner_cost true (Fin.last k)
      rw [inward_last] at h
      exact h.not_ge hle
    · rw [cost,cost,valley_base] at hle
      norm_num at hle
    · rw [cost,cost,valley_base] at hle
      norm_num at hle
  suffices he : y = parent x from ⟨he,he.symm ▸ (step x hc).2⟩
  induction x using sites with
  | center => exact (hc rfl).elim
  | inner | ends | leaves => exact Finset.mem_singleton.mp ha
  | spine s i =>
    simp only [neighbors,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact ((outer_cost s i).not_ge hle).elim
    · rfl
    · change _ ≤ valley k (i.val+1) at hle
      exact ((leaf_pos _ _ _).not_ge (hle.trans (valley_neg _ _).le)).elim
    · change _ ≤ valley k (i.val+1) at hle
      exact ((leaf_pos _ _ _).not_ge (hle.trans (valley_neg _ _).le)).elim

/-- A single downhill move removes exactly one step unless already at the root. -/
theorem height_step (x : Tree k) : height (parent x) = height x - 1 := by
  induction x using sites with
  | center | inner | ends => simp [height,parent]
  | leaves => rw [parent,height,height]; omega
  | spine s i =>
    rw [parent,height,inward]
    split
    · rw [height]
      dsimp only
      omega
    · rw [height]
      omega

/-- The steepest-descent search of section three terminates within ℓ steps. -/
theorem linear_search (x : Tree k) : (parent^[k+2]) x = apex := by
  have hm (n : ℕ) : height ((parent^[n]) x) = height x - n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',height_step,ih]; omega
  have hb : height x ≤ k+2 := by
    induction x using sites <;> rw [height] <;> omega
  have h := (hm (k+2)).trans (Nat.sub_eq_zero_of_le hb)
  generalize (parent^[k+2]) x = y at *
  induction y using sites with
  | center => rfl
  | inner | ends | spine | leaves => rw [height] at h; omega

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
