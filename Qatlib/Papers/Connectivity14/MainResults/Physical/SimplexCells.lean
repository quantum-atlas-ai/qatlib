/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Seven vertex classes around an arbitrary marked arc

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- Indices 0 through 6 correspond in order to a,b,c,d,e,f,g
of Fig. 3. The first argument is always the marked vertex. -/
def cell (u v : Vertex m) : Fin 7 :=
  if v.1 = u.1 then (if v.2.val = u.2.val then 0 else 1)
  else if v.1 = u.2.val then (if v.2.val = u.1 then 2 else 3)
  else if v.2.val = u.1 then 4
  else if v.2.val = u.2.val then 5 else 6

/-- Only the marked arc lies in class a. -/
theorem marked_cell : cell u v = 0 ↔ v = u := by
  rw [same]
  unfold cell
  split_ifs <;> grind

section
variable {F : Type} [CommRing F] {I : Type} [Fintype I] [DecidableEq I]

/-- Sum of a constant function changed at one point. -/
theorem one_change (k : I) (a b : F) :
    (∑ i : I, if i = k then a else b) = a + ((Fintype.card I:F)-1)*b := by
  have he : ∀ i, (if i = k then a else b) = b + if i = k then a-b else 0 := by
    intro i
    by_cases h : i = k <;> simp [h]
  simp only [he,Finset.sum_add_distrib,Fintype.sum_ite_eq',Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

/-- Sum of a constant function with two exceptional entries. -/
theorem two_changes {k l : I} (h : k ≠ l) (a b c : F) :
    (∑ i : I, if i = k then a else if i = l then b else c) =
      a + b + ((Fintype.card I:F)-2)*c := by
  have he : ∀ i, (if i = k then a else if i = l then b else c) =
      (if i = l then b else c) + if i = k then a-c else 0 := by
    intro i
    by_cases hi : i = k
    · simp [hi,h]
    · simp [hi]
  simp only [he,Finset.sum_add_distrib,one_change]
  ring

/-- The three kinds of clique sums in the seven-dimensional restriction. -/
def aggregate (u : Vertex m) (g : Fin 7 → F) (i : Label m) :=
  if i = u.1 then g 0 + ((m:F)-1)*g 1
  else if i = u.2.val then g 2 + ((m:F)-1)*g 3
  else g 4 + g 5 + ((m:F)-2)*g 6

/-- Sum over one complete clique for arbitrary class data. -/
theorem aggregate_eq (u : Vertex m) (g : Fin 7 → F) (i : Label m) :
    (∑ j : Arm i, g (cell u ⟨i,j⟩)) = aggregate u g i := by
  by_cases hi : i = u.1
  · subst i
    simp only [cell,aggregate,ite_true,apply_ite g,← Subtype.ext_iff]
    rw [one_change,arms]
  by_cases hj : i = u.2.val
  · subst i
    let l : Arm u.2.val := ⟨u.1,u.2.property.symm⟩
    have he : ∀ j : Arm u.2.val, j.val = u.1 ↔ j = l := fun _ =>
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    simp only [cell,aggregate,ite_eq_right hi,ite_true,apply_ite g,he]
    rw [one_change,arms]
  let k : Arm i := ⟨u.1,Ne.symm hi⟩
  let l : Arm i := ⟨u.2.val,Ne.symm hj⟩
  have hk : ∀ j : Arm i, j.val = u.1 ↔ j = k := fun _ =>
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have hl : ∀ j : Arm i, j.val = u.2.val ↔ j = l := fun _ =>
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have hkl : k ≠ l := fun e => u.2.property (congrArg Subtype.val e.symm)
  simp only [cell,aggregate,ite_eq_right hi,ite_eq_right hj,apply_ite g,hk,hl]
  rw [two_changes hkl,arms]

/-- Multiplicities of all seven classes. -/
theorem class_counts (u : Vertex m) (g : Fin 7 → F) :
    ∑ v, g (cell u v) = g 0 + ((m:F)-1)*g 1 + g 2 + ((m:F)-1)*g 3 +
      ((m:F)-1)*g 4 + ((m:F)-1)*g 5 + ((m:F)-1)*((m:F)-2)*g 6 := by
  rw [Fintype.sum_sigma]
  simp only [aggregate_eq,aggregate]
  rw [two_changes u.2.property.symm,Fintype.card_fin]
  push_cast
  ring

end

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
