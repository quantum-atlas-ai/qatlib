/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Spine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The simple graph and all five kinds of rows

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

/-- The displayed lists define a symmetric adjacency relation. -/
theorem flip {x y : Tree k} (h : y ∈ neighbors x) : x ∈ neighbors y := by
  induction x using sites with
  | center =>
    simp only [neighbors,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [neighbors,inward_last]
  | inner b =>
    simp only [neighbors,Finset.mem_singleton] at h
    subst y
    cases b <;> simp [neighbors]
  | ends s =>
    simp only [neighbors,Finset.mem_singleton] at h
    subst y
    simp [neighbors,prev_zero]
  | spine s i =>
    simp only [neighbors,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact back_prev _ _
    · exact back_inward _ _
    · simp [neighbors]
    · simp [neighbors]
  | leaves s i b =>
    simp only [neighbors,Finset.mem_singleton] at h
    subst y
    cases b <;> simp [neighbors]

/-- No vertex is on its own list. -/
theorem loopless (x : Tree k) : x ∉ neighbors x := by
  induction x using sites with
  | center | inner | ends | leaves => simp [neighbors,tip,middle,leaf,beam,apex]
  | spine s i =>
    simp only [neighbors,Finset.mem_insert,Finset.mem_singleton]
    unfold prev inward
    split <;> split <;> simp [beam,tip,apex,leaf,Fin.ext_iff] <;> omega

/-- The graph of equations (8)–(9), with the middle site shared. -/
def graph (k : ℕ) : SimpleGraph (Tree k) where
  Adj x y := y ∈ neighbors x
  symm := ⟨fun _ _ => flip⟩
  loopless := ⟨loopless⟩

instance (k : ℕ) : DecidableRel (graph k).Adj :=
  fun x y => inferInstanceAs (Decidable (y ∈ neighbors x))

/-- Extract the explicit list from mathlib's general neighborhood operator. -/
theorem around (x : Tree k) : (graph k).neighborFinset x = neighbors x := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  rfl

/-- Distinct leaves, different also from both spine neighbors. -/
theorem prev_leaf (s : Bool) (i : Fin (k+1)) (b : Bool) : prev s i ≠ leaf s i b := by
  unfold prev
  split <;> simp [beam,tip,leaf]

/-- The inward site never coincides with a leaf at the current site. -/
theorem inward_leaf (s : Bool) (i : Fin (k+1)) (b : Bool) : inward s i ≠ leaf s i b := by
  unfold inward
  split <;> simp [beam,apex,leaf]

/-- Each noncentral interior site has two spine and two leaf neighbors. -/
theorem degree_beam (s : Bool) (i : Fin (k+1)) : (graph k).degree (beam s i) = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,around,neighbors]
  simp [prev_ne,prev_leaf,inward_leaf,Finset.card_insert_of_notMem]

/-- Four distinct neighbors at the middle. -/
theorem degree_apex (k : ℕ) : (graph k).degree apex = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,around,neighbors]
  simp [beam,middle,Finset.card_insert_of_notMem]

/-- A four-term row at a noncentral site. -/
theorem sum_beam (f : Tree k → ℝ) (s : Bool) (i : Fin (k+1)) :
    ∑ y ∈ (graph k).neighborFinset (beam s i), f y =
      f (prev s i)+f (inward s i)+f (leaf s i false)+f (leaf s i true) := by
  rw [around,neighbors]
  rw [Finset.sum_insert (by simp [prev_ne,prev_leaf]),Finset.sum_insert (by simp [inward_leaf]),
    Finset.sum_insert (by simp [leaf]),Finset.sum_singleton]
  ring

/-- The mirrored branches enter the central equation with the same weight. -/
theorem sum_apex (f : Tree k → ℝ) :
    ∑ y ∈ (graph k).neighborFinset apex, f y =
      f (beam false (Fin.last k))+f (beam true (Fin.last k))+f (middle false)+f (middle true) := by
  rw [around,neighbors]
  rw [Finset.sum_insert (by simp [beam,middle]),Finset.sum_insert (by simp [beam,middle]),
    Finset.sum_insert (by simp [middle]),Finset.sum_singleton]
  ring

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
