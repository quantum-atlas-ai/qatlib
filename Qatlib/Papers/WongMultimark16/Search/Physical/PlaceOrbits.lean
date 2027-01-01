/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TagValue
public import Qatlib.Papers.WongMultimark16.Search.Physical.PlaceLabels
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The five orbits of unordered pairs under graph automorphisms

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n : ℕ} {u v w z : Vertex m} {F G : Finset (Vertex m)} {i j : Fin 5}

namespace Placement

/-- An injection of the distinguished clique labels can be replaced by
any other through a single permutation of all the labels. -/
theorem align (e f : Fin n ↪ Label m) :
    ∃ σ : Equiv.Perm (Label m), ∀ i, σ (e i) = f i := by
  classical
  let ψ := e.toEquivRange.symm.trans f.toEquivRange
  refine ⟨ψ.extendSubtype,?_⟩
  intro i
  rw [Equiv.extendSubtype_apply_of_mem ψ _ (show e i ∈ Set.range e from ⟨i,rfl⟩)]
  change (f.toEquivRange (e.toEquivRange.symm (e.toEquivRange i))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Every layout with the same index can be obtained by simultaneous
relabeling of the two coordinates on the whole graph. -/
theorem Shows.sufficient (h : Shows i F) (ht : Shows i G) :
    ∃ σ : Equiv.Perm (Label m), F.map (action σ).toEmbedding = G := by
  fin_cases i <;> obtain ⟨e,rfl⟩ := h <;> obtain ⟨f,rfl⟩ := ht
  all_goals
    obtain ⟨σ,hσ⟩ := align e f
    refine ⟨σ,?_⟩
    first | unfold together | unfold Reciprocal.pair | unfold CommonHead.pair |
      unfold DisjointEnds.pair | unfold Chain.pair
    rw [Finset.map_insert,Finset.map_singleton]
    congr 1
    · apply same.mpr
      exact ⟨hσ _,hσ _⟩
    · congr 1
      apply same.mpr
      exact ⟨hσ _,hσ _⟩

/-- Having the same diagram index is equivalent to being related by
an arbitrary automorphism of the physical graph. -/
theorem orbits (hm : 3 ≤ m) (h : Shows i F) (ht : Shows j G) :
    (∃ σ : Equiv.Perm (Vertex m), Preserves σ ∧ F.map σ.toEmbedding = G) ↔ i = j := by
  constructor
  · rintro ⟨σ,hs,he⟩
    exact h.necessary hm ht hs he
  rintro rfl
  obtain ⟨σ,hσ⟩ := h.sufficient ht
  exact ⟨action σ,invariant σ,hσ⟩

/-- Every two-mark set is assigned to exactly one diagram. -/
theorem classification (hf : F.card = 2) : ∃! i, Shows i F := by
  obtain ⟨u,v,hn,rfl⟩ := Finset.card_eq_two.mp hf
  obtain ⟨i,h⟩ := exhaustion hn
  exact ⟨i,h,fun _ ht => ht.unique h⟩

/-- For M ≥ 3 there are no empty orbits, independently of the extra
size restrictions needed for every normalized color to exist. -/
theorem realized (hm : 3 ≤ m) (i : Fin 5) :
    ∃ F : Finset (Vertex m), F.card = 2 ∧ Shows i F := by
  suffices ∃ F : Finset (Vertex m), Shows i F by
    obtain ⟨F,h⟩ := this
    obtain ⟨u,v,hn,rfl,_⟩ := h.pair
    exact ⟨_,Finset.card_pair hn,h⟩
  fin_cases i <;> exact ⟨_,Fin.castLEEmb (by omega),rfl⟩

end Placement

end Qatlib.Papers.WongMultimark16.Search.Physical
