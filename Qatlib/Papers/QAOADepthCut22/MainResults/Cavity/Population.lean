/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Relabel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complete-graph sums with one distinguished edge

Relate the recursive partition function to the explicit product over
all unordered pairs, including the interaction between both marked
endpoints and all remaining sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


variable {n : ℕ} {A : Type} (K : A → A → ℂ)

/-- Product of the complete set of ordinary interactions. -/
def bondsWeight (z : Fin n → A) := ∏ e, onPair K z e

/-- The marked edge has value R in place of its ordinary interaction. -/
def markedWeight (R : A → A → ℂ) (z : Fin n → A) (e : Bond n) :=
  ∏ d, if d = e then onPair R z d else onPair K z d

theorem cons_weight (a : A) (z : Fin n → A) :
    bondsWeight K (Fin.cons (α := fun _ => A) a z) = (∏ i, K a (z i)) * bondsWeight K z := by
  rw [bondsWeight,bond_prod]
  simp only [incident,skip,onPair,Fin.cons_zero,Fin.cons_succ,bondsWeight]

theorem vertex_weight (w : A → ℂ) (a : A) (z : Fin n → A) :
    (∏ i, w (Fin.cons (α := fun _ => A) a z i)) = w a * ∏ i, w (z i) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem population [Fintype A] (m : ℕ) (w : A → ℂ) :
    partition K Finset.univ m w = ∑ z : Fin m → A, (∏ i, w (z i)) * bondsWeight K z := by
  induction m generalizing w with
  | zero => simp [partition,bondsWeight,Bond]
  | succ m ih =>
    rw [partition,← (Fin.consEquiv (fun _ : Fin (m+1) => A)).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    change _ = (∏ i, w (Fin.cons (α := fun _ => A) a z i)) * bondsWeight K (Fin.cons (α := fun _ => A) a z)
    rw [vertex_weight,cons_weight]
    simp only [attach,Finset.prod_mul_distrib]
    ring

theorem marked_weight (R : A → A → ℂ) (a b : A) (z : Fin n → A) :
    markedWeight K R (Fin.cons (α := fun _ => A) a (Fin.cons (α := fun _ => A) b z)) (first n) =
      R a b * (∏ i, K a (z i) * K b (z i)) * bondsWeight K z := by
  let v := Fin.cons (α := fun _ => A) b z
  let y := Fin.cons (α := fun _ => A) a v
  have he (j : Fin (n+1)) : incident j = first n ↔ j = 0 := by
    constructor
    · intro h
      exact Fin.succ_injective _ (congrArg (fun e : Bond (n+2) => e.val.2) h)
    · rintro rfl; rfl
  have h₁ : ∏ j, (if incident j = first n then onPair R y (incident j) else
        onPair K y (incident j)) = R a b * ∏ i, K a (z i) := by
    rw [Fin.prod_univ_succ]
    simp only [he,Fin.succ_ne_zero,ite_true,ite_false]
    simp only [incident,onPair,y,v,Fin.cons_zero,Fin.cons_succ]
  have h₂ : ∏ e, (if skip e = first n then onPair R y (skip e) else
        onPair K y (skip e)) = bondsWeight K v := by
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [first,ite_eq_right (Ne.symm (incident_ne_skip 0 e))]
    simp only [skip,onPair,y,Fin.cons_succ]
  rw [markedWeight,bond_prod,h₁,h₂]
  unfold v
  rw [cons_weight,Finset.prod_mul_distrib]
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
