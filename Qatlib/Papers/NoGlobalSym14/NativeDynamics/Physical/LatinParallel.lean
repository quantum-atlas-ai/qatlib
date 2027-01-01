/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Common neighbors of incident cells

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {L : Board A} {i j k : Fin 3} {a b : A}

/-- Two transversals survive after excluding the shared direction. -/
abbrev Other (i : Fin 3) := {p : Dart // p.val.1 ≠ i ∧ p.val.2 ≠ i}

/-- Exact count of transversals for adjacent cells. -/
theorem two (i : Fin 3) : Fintype.card (Other i) = 2 := by fin_cases i <;> decide

variable {x y : Cell L}

/-- Delete both endpoints from their common line. -/
abbrev Interior (e : x.val i = y.val i) :=
  {z : Line L i (x.val i) // ¬ (z = ⟨x,rfl⟩ ∨ z = ⟨y,e.symm⟩)}

/-- The remaining intersections are admissible. -/
theorem other_admissible (h : x ≠ y) (e : x.val i = y.val i) (p : Other i) : admissible x y p.val :=
  ⟨fun t => p.property.1 (unique h t e),fun t => p.property.2 (unique h t e)⟩

/-- A transversal intersection cannot be on the common line. -/
theorem off_line (h : x ≠ y) (e : x.val i = y.val i) (p : Other i) : (cross x y p.val).val i ≠ x.val i := by
  have hx := ((graph L).mem_commonNeighbors.mp (common (other_admissible h e p))).1
  exact fun t => p.property.1 (unique hx.ne (first x y p.val).symm t.symm)

/-- The common neighbors split into interior points and two intersections. -/
def splitCommon (h : x ≠ y) (e : x.val i = y.val i) :
    Interior e ⊕ Other i ≃ (graph L).commonNeighbors x y := by
  let f : Interior e → (graph L).commonNeighbors x y := fun z =>
    ⟨z.val.val, (graph L).mem_commonNeighbors.mpr
      ⟨⟨fun u => z.property (.inl (Subtype.ext u.symm)),i,z.val.property.symm⟩,
       ⟨fun u => z.property (.inr (Subtype.ext u.symm)),i,e.symm.trans z.val.property.symm⟩⟩⟩
  let g : Other i → (graph L).commonNeighbors x y := fun p =>
    ⟨cross x y p.val,common (other_admissible h e p)⟩
  have dis (z : Interior e) (p : Other i) (u : g p = f z) : False :=
    off_line h e p ((congrArg (fun t => t.val.val i) u).trans z.val.property)
  apply Equiv.ofBijective (Sum.elim f g)
  constructor
  · rintro (z|p) (w|q) u
    · have hz : z.val.val = w.val.val :=
        congrArg (fun t : (graph L).commonNeighbors x y => t.val) u
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext hz))
    · exact (dis z q u.symm).elim
    · exact (dis w p u).elim
    · exact congrArg Sum.inr (Subtype.ext
        (cross_unique (other_admissible h e p) (congrArg Subtype.val u)))
  · rintro ⟨z,hz⟩
    obtain ⟨hx,hy⟩ := (graph L).mem_commonNeighbors.mp hz
    by_cases he : z.val i = x.val i
    · refine ⟨.inl ⟨⟨z,he⟩,?_⟩,rfl⟩
      rintro (u|u)
      · exact hx.ne (congrArg Subtype.val u).symm
      · exact hy.ne (congrArg Subtype.val u).symm
    obtain ⟨j,hj⟩ := hx.2
    obtain ⟨k,hk⟩ := hy.2
    have hj' : j ≠ i := by rintro rfl; exact he hj.symm
    have hk' : k ≠ i := by rintro rfl; exact he (hk.symm.trans e.symm)
    have hne : j ≠ k := by
      rintro rfl
      exact hj' (unique h (hj.trans hk.symm) e)
    let p : Dart := ⟨(j,k),hne⟩
    exact ⟨.inr ⟨p,hj',hk'⟩,Subtype.ext
      (determine hne ((first x y p).trans hj) ((second x y p).trans hk))⟩

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
