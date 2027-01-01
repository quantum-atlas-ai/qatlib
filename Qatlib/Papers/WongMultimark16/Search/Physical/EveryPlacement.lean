/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PlaceOrbits
public import Qatlib.Papers.WongMultimark16.Search.Physical.EntryA
public import Qatlib.Papers.WongMultimark16.Search.Physical.EntryB
public import Qatlib.Papers.WongMultimark16.Search.Physical.EntryC
public import Qatlib.Papers.WongMultimark16.Search.Physical.EntryD
public import Qatlib.Papers.WongMultimark16.Search.Physical.EntryE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The search certificate for any two marked vertices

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

/-- Number of occupied cliques. -/
def active (i : Fin 5) : ℕ := if i = 0 then 1 else 2

/-- Number of marks per occupied clique. -/
def weight (i : Fin 5) : ℕ := if i = 0 then 2 else 1

/-- A blue row has M−q vertices. -/
def offset (i : Fin 5) : ℕ := ![2,1,2,3,2] i

/-- Every orbit is covered by its actual color-state transfer certificate. -/
theorem Shows.certificate (h : Shows i F) (hm : 5 ≤ m) :
    ∃ G B, TableOne (active i) (weight i) (offset i) F G B := by
  fin_cases i <;> obtain ⟨e,rfl⟩ := h
  · rw [together_marks]
    have hn : e 0 ∉ ({e 1,e 2} : Finset (Label m)) := by simp
    exact ⟨_,_,SameClique.entry (k := 2) hn (Finset.card_pair
      (e.injective.ne (by decide : (1:Fin 3) ≠ 2))) (by decide) (by omega)⟩
  · exact ⟨_,_,Reciprocal.entry e (by omega)⟩
  · exact ⟨_,_,CommonHead.entry e (by omega)⟩
  · exact ⟨_,_,DisjointEnds.entry e hm⟩
  · exact ⟨_,_,Chain.entry e (by omega)⟩

/-- Determine the rate using only the starting cliques of the marks. -/
def single (F : Finset (Vertex m)) : Prop := ∀ u ∈ F, ∀ v ∈ F, u.1 = v.1

/-- All nonzero indices require one mark per active clique. -/
theorem Shows.test (h : Shows i F) : single F ↔ i = 0 := by
  obtain ⟨u,v,_,rfl,he⟩ := h.pair
  rw [← he]
  have ht : single {u,v} ↔ u.1 = v.1 := by
    constructor
    · exact fun hs => hs u (by simp) v (by simp)
    intro hs
    simp [single,hs]
  rw [ht]
  unfold tag
  split_ifs <;> simp_all

/-- Choose either row of the timing table without any dependence on
the bridge or head positions. -/
theorem layout (hf : F.card = 2) (hm : 5 ≤ m) :
    (single F ∧ ∃ R : Finset (Label m), R.card = 1 ∧ Layout R F 2) ∨
    (¬single F ∧ ∃ R : Finset (Label m), R.card = 2 ∧ Layout R F 1) := by
  obtain ⟨i,h,_⟩ := classification hf
  obtain ⟨G,B,ht⟩ := h.certificate hm
  obtain ⟨R,hr,hl,_⟩ := ht.2.2.2.2.2
  by_cases hi : i = 0
  · subst i
    exact .inl ⟨h.test.mpr rfl,R,hr,hl⟩
  simp only [active,weight,ite_eq_right hi] at hr hl
  exact .inr ⟨mt h.test.mp hi,R,hr,hl⟩

end Placement

end Qatlib.Papers.WongMultimark16.Search.Physical
