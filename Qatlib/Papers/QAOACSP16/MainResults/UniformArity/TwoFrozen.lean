/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.TwoLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both derivatives can be nonzero at a common frozen assignment

Distinct scopes meet at most at j. The two nonzero derivative witnesses
therefore prescribe compatible values of the other sites. A uniform
assignment realizes these prescriptions with probability at least 4⁻ᵏ.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Arity

open PredicateFour.CSPModel PredicateFour.Typicality Greedy

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

private theorem value (Q : Predicate V) (j : V) (hb : ∀ x, Q.val x = 0 ∨ Q.val x = 1)
    {x y : V → Bool} (hx : Greedy.slope Q j x ≠ 0)
    (hy : ∀ v ∈ Q.scope, v ≠ j → y v = x v) : Greedy.slope Q j y ^ 2 = 1/4 := by
  have he : Greedy.slope Q j y = Greedy.slope Q j x := by
    rw [Greedy.slope,Greedy.slope,slice_eq Q j hy,slice_eq Q j hy]
  rw [he]
  rcases MeanRule.values Q j hb x with h|h|h <;> simp [h] at hx <;> norm_num [h]

/-- A simultaneous nonzero observation for disjoint reduced scopes.
Only the two realized tables enter this estimate. -/
theorem two_frozen (Q R : Predicate V) (j : V)
    (hq : ∀ x, Q.val x = 0 ∨ Q.val x = 1) (hr : ∀ x, R.val x = 0 ∨ R.val x = 1)
    (hj : j ∈ Q.scope) (hj' : j ∈ R.scope)
    (hw : Q.scope.card ≤ k) (hw' : R.scope.card ≤ k)
    (hs : (Q.scope ∩ R.scope).card ≤ 1)
    (ht : Walsh.coeff Q.val Q.scope ≠ 0) (ht' : Walsh.coeff R.val R.scope ≠ 0) :
    (1/16)*(1/(4:ℝ)^k) ≤ uniformCube.expect (fun x =>
      Greedy.slope Q j x ^ 2 * Greedy.slope R j x ^ 2) := by
  obtain ⟨y,hy⟩ := of_top Q j hj ht
  obtain ⟨z,hz⟩ := of_top R j hj' ht'
  let t (v : V) := if v ∈ Q.scope then y v else z v
  let S := Q.scope ∪ R.scope
  have hb : S.card ≤ 2*k :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add hw hw').trans_eq (two_mul k).symm)
  have he (x : V → Bool) :
      1/16 * (if matchOn S t x then 1 else 0) ≤
        Greedy.slope Q j x ^ 2 * Greedy.slope R j x ^ 2 := by
    split
    · next hx =>
      have hl (v : V) (hv : v ∈ Q.scope) (_ : v ≠ j) : x v = y v :=
        (hx _ (Finset.mem_union_left _ hv)).trans (ite_eq_left hv)
      have hrr (v : V) (hv : v ∈ R.scope) (hne : v ≠ j) : x v = z v := by
        have hn : v ∉ Q.scope := fun h => hne (Finset.card_le_one.mp hs _
          (Finset.mem_inter.mpr ⟨h,hv⟩) _ (Finset.mem_inter.mpr ⟨hj,hj'⟩))
        exact (hx _ (Finset.mem_union_right _ hv)).trans (ite_eq_right hn)
      rw [value Q j hq hy hl,value R j hr hz hrr]
      norm_num
    rw [mul_zero]
    positivity
  have hh := Avg.mono uniformCube he
  rw [Avg.mul] at hh
  have hp := match_lower hb t
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num] at hp
  exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans hh

end Qatlib.Papers.QAOACSP16.MainResults.Arity
