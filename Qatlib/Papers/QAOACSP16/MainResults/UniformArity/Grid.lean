/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.RandomMask
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Auxiliary
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A grid of marked sites and shared auxiliary variables

Each center c has one clause per column. At position t the clause
uses a common auxiliary variable indexed by all coordinates of c
except t. Its fiber has size s. Coordinates outside these fibers
are harmless isolated variables.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

open Dependence

/-- Marked variables in the grid. -/
abbrev Center (h s : ℕ) := Fin h → Fin s

/-- A column, an axis, and the retained coordinates of the center. -/
abbrev Aux (h s d : ℕ) := Fin d × Fin h × (Fin h → Option (Fin s))

/-- All variables. The central and auxiliary parts are disjoint. -/
abbrev Site (h s d : ℕ) := Center h s ⊕ Aux h s d

variable {h s d m : ℕ}

/-- Forget one coordinate of a grid point. -/
def mask (c : Center h s) (t u : Fin h) : Option (Fin s) :=
  if u = t then none else some (c u)

/-- Equality of masked points implies equality off the discarded axis. -/
theorem same {c c' : Center h s} {t : Fin h} (he : mask c t = mask c' t)
    {u : Fin h} (hu : u ≠ t) : c u = c' u := by
  simpa [mask,hu] using congrFun he u

/-- Points with the same masked address on two different axes coincide. -/
theorem recover {c c' : Center h s} {t u : Fin h}
    (ht : mask c t = mask c' t) (hu : mask c u = mask c' u) (hne : t ≠ u) :
    c = c' := by
  funext v
  by_cases hv : v = t
  · subst v
    exact same hu hne
  exact same ht hv

/-- Masking removes the coordinate regardless of its new value. -/
theorem update (c : Center h s) (t : Fin h) (x : Fin s) :
    mask (Function.update c t x) t = mask c t := by
  funext u
  by_cases he : u = t <;> simp [mask,he]

variable (e : Fin m ≃ Center h s × Fin d)

/-- The marked site of a clause. -/
def root (i : Fin m) : Site h s d := Sum.inl (e i).1

/-- Its auxiliary input along a particular axis. -/
def bit (i : Fin m) (t : Fin h) : Site h s d :=
  Sum.inr ((e i).2,t,mask (e i).1 t)

/-- The h auxiliary sites. -/
def bag (i : Fin m) := Finset.univ.image (bit e i)

/-- The full scope has one additional center variable. -/
def scope (i : Fin m) := insert (root e i) (bag e i)

/-- The h auxiliary inputs are distinct. -/
theorem injective_bit (i : Fin m) : Function.Injective (bit e i) := by
  intro t u h
  simp [bit] at h
  exact h.1

/-- Auxiliary membership. -/
theorem member (i : Fin m) (t : Fin h) : bit e i t ∈ bag e i :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The cardinality is exactly h. -/
theorem size (i : Fin m) : (bag e i).card = h := by
  rw [bag,Finset.card_image_of_injective _ (injective_bit e i),
    Finset.card_univ,Fintype.card_fin]

/-- Centers are never auxiliary bits. -/
theorem separate (i : Fin m) (c : Center h s) : Sum.inl c ∉ bag e i := by
  simp [bag,bit]

/-- Marked membership is determined by the center alone. -/
theorem at_center (i : Fin m) (c : Center h s) :
    Sum.inl c ∈ scope e i ↔ c = (e i).1 := by
  simp [scope,root,separate e i c]

/-- Auxiliary membership is determined by the column and masked center. -/
theorem at_aux (i : Fin m) (l : Fin d) (t : Fin h) (w : Fin h → Option (Fin s)) :
    Sum.inr (l,t,w) ∈ scope e i ↔ (e i).2 = l ∧ mask (e i).1 t = w := by
  simp [scope,root,bag,bit]

/-- Full arity including the center. -/
theorem arity (i : Fin m) : (scope e i).card = h+1 := by
  rw [scope,root,Finset.card_insert_of_notMem (separate e i _),size]

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
