/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Program
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-!
# A three-vertex instance with six legal states

Use the isolated vertex for a Boolean coordinate and record which,
if any, endpoint of the edge is occupied. This gives an exact
enumeration of the constrained basis in Section VII.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent.OneEdge

/-- The edge has endpoints `some false` and `some true`. Vertex
`none` is isolated. -/
def graph : SimpleGraph (Option Bool) where
  Adj u v := u = some false ∧ v = some true ∨ u = some true ∧ v = some false
  symm := ⟨by grind⟩
  loopless := ⟨by grind⟩

/-- The two coordinates are the isolated bit and the selected endpoint. -/
def label (a : Bool) (j : Option Bool) : Legal graph where
  bits v := match v with
    | none => a
    | some w => decide (j = some w)
  valid := by
    intro u v h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases j with _|(_|_) <;> simp

/-- Exact parametrization of all legal strings, with no omitted outcomes. -/
def labels : Bool × Option Bool ≃ Legal graph where
  toFun i := label i.1 i.2
  invFun x := (x.bits none, if x.bits (some false) then some false
    else if x.bits (some true) then some true else none)
  left_inv := by
    rintro ⟨a,_|(_|_)⟩ <;> rfl
  right_inv := by
    intro x
    apply Legal.ext
    funext v
    have hh := x.valid (some false) (some true) (Or.inl ⟨rfl,rfl⟩)
    rcases v with _|(_|_) <;> cases hu : x.bits (some false) <;>
      cases hv : x.bits (some true) <;> simp [hu,hv,label] at hh ⊢

/-- The legal subspace has exactly six basis vectors. -/
theorem size : Fintype.card (Legal graph) = 6 := by
  rw [← Fintype.card_congr labels]
  simp

/-- Sum any basis observable using the six concrete labels. -/
theorem sum_legal {A : Type} [AddCommMonoid A] (f : Legal graph → A) :
    ∑ x, f x = ∑ a : Bool, ∑ j : Option Bool, f (label a j) := by
  rw [← labels.sum_comp f,Fintype.sum_prod_type]
  rfl

/-- The two components contribute additively to Eq. (37). -/
theorem cost_label (a : Bool) (j : Option Bool) :
    cost graph (label a j) = (if a then 1 else 0) + (if j.isSome then 1 else 0) := by
  rw [cost_eq,Fintype.sum_option,Fintype.sum_bool]
  rcases j with _|(_|_) <;> simp [label]

/-- The most vertices that can be selected are the isolated one
and exactly one endpoint. -/
theorem optimum : IsGreatest (Set.range (cost graph)) 2 := by
  refine ⟨⟨label true (some true),by simp [cost_label]; norm_num⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨⟨a,j⟩,rfl⟩ := labels.surjective x
  change cost graph (label a j) ≤ 2
  rw [cost_label]
  split <;> split <;> norm_num

end Qatlib.Papers.QAOAOrig14.MainResults.Independent.OneEdge
