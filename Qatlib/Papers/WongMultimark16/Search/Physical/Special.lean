/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PairChart
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint types for an arbitrary list of distinguished cliques

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


/-- Label the distinguished cliques separately and assign every
other clique the last type. -/
def special (e : Fin n ↪ Label m) (i : Label m) : Fin (n+1) :=
  if h : ∃ j, e j = i then (Classical.choose h).castSucc else Fin.last n

/-- All named types are singletons. -/
def populations (m n : ℕ) (t : Fin (n+1)) :=
  if t = Fin.last n then m+1-n else 1

/-- The point in the given list receives exactly its listed index. -/
theorem special_at (e : Fin n ↪ Label m) (j : Fin n) :
    special e (e j) = j.castSucc := by
  have h : ∃ k, e k = e j := ⟨j,rfl⟩
  rw [special,dite_eq_left h,e.injective (Classical.choose_spec h)]

/-- A non-bulk type is realized by just its distinguished clique. -/
theorem special_eq (e : Fin n ↪ Label m) (j : Fin n) (i : Label m) :
    special e i = j.castSucc ↔ i = e j := by
  constructor
  · unfold special
    split
    next h =>
      intro h₁
      have he := Fin.castSucc_injective _ h₁
      rw [← he]
      exact h.choose_spec.symm
    next => exact fun h => False.elim ((Fin.castSucc_ne_last j).symm h)
  rintro rfl
  exact special_at e j

/-- Bulk labels are exactly the labels outside the list. -/
theorem special_bulk (e : Fin n ↪ Label m) (i : Label m) :
    special e i = Fin.last n ↔ i ∉ Finset.univ.map e := by
  by_cases h : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := h
    simp [special_at]
  simp [special,h,Finset.mem_map]

/-- The last type contains all M+1−n remaining complete graphs. -/
theorem special_counts (e : Fin n ↪ Label m) :
    Counts (special e) (populations m n) := by
  intro t
  refine Fin.lastCases ?_ (fun j => ?_) t
  · have he : Finset.univ.filter (fun i => special e i = Fin.last n) =
        (Finset.univ.map e)ᶜ := by ext i; simp [special_bulk]
    rw [he,Finset.card_compl,Finset.card_map]
    simp [Label,populations]
  · have he : Finset.univ.filter (fun i => special e i = j.castSucc) = {e j} := by
      ext i
      rw [Finset.mem_filter,Finset.mem_singleton,special_eq]
      simp
    rw [he,Finset.card_singleton,populations,ite_eq_right (Fin.castSucc_ne_last j)]

/-- The numbered representative for each sufficiently large instance. -/
def listed (h : n ≤ m+1) : Fin n ↪ Label m :=
  ⟨Fin.castLE h,Fin.castLE_injective h⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
