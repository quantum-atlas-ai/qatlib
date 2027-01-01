/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Coordinates

@[expose] public section

/-!
# Selecting a unique point on a compact set of tied optima
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization Set
variable {ι : Type}

/-- Lexicographic comparison in a fixed coordinate order. The
initial rule prefers a larger coordinate. Equality keeps all
remaining tie breakers active. -/
def Priority : List ι → (ι → ℝ) → (ι → ℝ) → Prop
  | [],_,_ => True
  | i :: is,x,y => y i ≤ x i ∧ (y i = x i → Priority is x y)

/-- If both tie orders hold then all the listed coordinates agree. -/
theorem priority_eq {x y : ι → ℝ} {is : List ι} (hx : Priority is x y)
    (hy : Priority is y x) : ∀ i ∈ is, x i = y i := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [Priority] at hx hy
    have e := le_antisymm hy.1 hx.1
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact e
    exact ih (hx.2 e.symm) (hy.2 e) _ hj

/-- A priority winner exists on any nonempty compact set. The proof
takes a maximum on a nested compact face at every step, allowing
ties of arbitrary dimension. -/
theorem priority_exists (is : List ι) {s : Set (ι → ℝ)}
    (hs : IsCompact s) (hn : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, Priority is x y := by
  induction is generalizing s with
  | nil =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,fun _ _ => trivial⟩
  | cons i is ih =>
    obtain ⟨z,hz,hm⟩ := hs.exists_isMaxOn hn (continuous_apply i).continuousOn
    have hc : IsCompact (s ∩ {x | x i = z i}) :=
      hs.inter_right (isClosed_eq (continuous_apply i) continuous_const)
    obtain ⟨x,⟨hx,he⟩,h⟩ := ih hc ⟨z,hz,rfl⟩
    change x i = z i at he
    refine ⟨x,hx,fun y hy => ?_⟩
    rw [Priority]
    exact ⟨(hm hy).trans_eq he.symm,fun h' => h y ⟨hy,h'.trans he⟩⟩

open scoped Classical

/-- A fixed coordinate order independent of all input weights. -/
def order (ι : Type) [Fintype ι] : List ι := Finset.univ.toList

/-- The list includes every coordinate, also in a zero-dimensional
problem where equality is vacuous. -/
theorem order_antisymm [Fintype ι] {x y : ι → ℝ} (hx : Priority (order ι) x y)
    (hy : Priority (order ι) y x) : x = y :=
  funext fun i => priority_eq hx hy i (by simp [order])

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
