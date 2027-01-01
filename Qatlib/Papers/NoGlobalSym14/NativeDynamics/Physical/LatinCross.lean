/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Common neighbors off the shared line

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {L : Board A} {i j k : Fin 3} {a b : A}

/-- An ordered pair of distinct directions. -/
abbrev Dart := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

/-- There are six transverse intersections before any exclusions. -/
theorem six : Fintype.card Dart = 6 := by decide

/-- The intersection of a line through each endpoint. -/
def cross (x y : Cell L) (p : Dart) :=
  meetAt L p.property (x.val p.val.1) (y.val p.val.2)

variable {x y : Cell L}

/-- The first line passes through the first endpoint. -/
theorem first (x y : Cell L) (p : Dart) : (cross x y p).val p.val.1 = x.val p.val.1 :=
  left L p.property _ _

/-- The second line passes through the second endpoint. -/
theorem second (x y : Cell L) (p : Dart) : (cross x y p).val p.val.2 = y.val p.val.2 :=
  right L p.property _ _

/-- Both lines must avoid the other endpoint. -/
def admissible (x y : Cell L) (p : Dart) :=
  x.val p.val.1 ≠ y.val p.val.1 ∧ x.val p.val.2 ≠ y.val p.val.2

/-- The two independent coordinates give a common neighbor. -/
theorem common {p : Dart} (h : admissible x y p) :
    cross x y p ∈ (graph L).commonNeighbors x y := by
  apply (graph L).mem_commonNeighbors.mpr
  refine ⟨⟨?_,p.val.1,(first x y p).symm⟩,⟨?_,p.val.2,(second x y p).symm⟩⟩
  · exact fun e => h.2 ((congrArg (fun z : Cell L => z.val p.val.2) e).trans (second x y p))
  · exact fun e => h.1 ((first x y p).symm.trans
      (congrArg (fun z : Cell L => z.val p.val.1) e.symm))

/-- The directions are recoverable from the intersection. -/
theorem cross_unique {p q : Dart} (hp : admissible x y p)
    (e : cross x y p = cross x y q) : p = q := by
  obtain ⟨hx,hy⟩ := (graph L).mem_commonNeighbors.mp (common hp)
  apply Subtype.ext
  exact Prod.ext (unique hx.ne (first x y p).symm (by rw [e,first]))
    (unique hy.ne (second x y p).symm (by rw [e,second]))

/-- For nonadjacent endpoints every ordered pair occurs. -/
def allCross (he : x ≠ y) (hn : ¬ (graph L).Adj x y) :
    Dart ≃ (graph L).commonNeighbors x y := by
  have ha (p : Dart) : admissible x y p :=
    ⟨fun e => hn ⟨he,_,e⟩,fun e => hn ⟨he,_,e⟩⟩
  apply Equiv.ofBijective (fun p => ⟨cross x y p,common (ha p)⟩)
  constructor
  · exact fun p _ e => cross_unique (ha p) (congrArg Subtype.val e)
  · rintro ⟨z,hz⟩
    obtain ⟨hx,hy⟩ := (graph L).mem_commonNeighbors.mp hz
    obtain ⟨i,hi⟩ := hx.2
    obtain ⟨j,hj⟩ := hy.2
    have h : i ≠ j := by
      rintro rfl
      exact hn ⟨he,i,hi.trans hj.symm⟩
    let p : Dart := ⟨(i,j),h⟩
    exact ⟨p,Subtype.ext (determine h ((first x y p).trans hi) ((second x y p).trans hj))⟩

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
