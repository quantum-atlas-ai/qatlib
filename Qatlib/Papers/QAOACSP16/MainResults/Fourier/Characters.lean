/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.PredicateFour.FamilySupport
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Walsh coefficients on the actual variable register

The sign convention is the one used by the CSP predicates. Both
orthogonality and Fourier inversion hold for an arbitrary finite
site type. Coordinates outside a predicate's scope disappear.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Walsh

open PredicateFour.CSPModel PredicateFour.Typicality PredicateFour.CSPFamily
open PredicateFour.FamilySupport TypicalQaoa.QaoaState

variable {V : Type}

/-- Absolute value of each character. -/
theorem abs_char (S : Finset V) (x : V → Bool) : |charFun S x| = 1 := by
  classical
  rcases charFun_eq_one_or_neg_one S x with h|h <;> simp [h]

/-- Each character is its own inverse. -/
theorem mul_self (S : Finset V) (x : V → Bool) : charFun S x * charFun S x = 1 := by
  classical
  rcases charFun_eq_one_or_neg_one S x with h|h <;> simp [h]

/-- The product kernel on a finite subset of the variables. -/
theorem kernel (S : Finset V) (x y : V → Bool) :
    ∏ v ∈ S, (1 + sgn (x v) * sgn (y v)) =
      ∑ T ∈ S.powerset, charFun T x * charFun T y := by
  rw [Finset.prod_one_add]
  exact Finset.sum_congr rfl fun T _ => Finset.prod_mul_distrib

variable [Fintype V] [DecidableEq V]

/-- Uniform Walsh coefficient of an arbitrary real-valued function. -/
def coeff (f : (V → Bool) → ℝ) (S : Finset V) :=
  uniformExpect fun x => f x * charFun S x

/-- The constant coefficient is the ordinary uniform mean. -/
theorem empty (f : (V → Bool) → ℝ) : coeff f ∅ = uniformExpect f := by
  simp [coeff,charFun]

/-- A coefficient vanishes if the function ignores one of its sites. -/
theorem ignored {f : (V → Bool) → ℝ} {S : Finset V} {v : V}
    (hv : v ∈ S) (hf : ∀ x, f (flipAt v x) = f x) : coeff f S = 0 := by
  have h := sum_flipAt (fun x => f x * charFun S x) v
  simp only [hf,charFun_flipAt,hv,ite_true,mul_neg,Finset.sum_neg_distrib] at h
  unfold coeff uniformExpect
  rw [show (∑ x, f x * charFun S x) = 0 by linarith,zero_div]

/-- Every term outside the declared scope vanishes. -/
theorem outside (P : Predicate V) {S : Finset V} (hs : ¬ S ⊆ P.scope) :
    coeff P.val S = 0 := by
  obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp hs
  exact ignored hv fun x => P.locality _ _ fun u hu =>
    Function.update_of_ne (show u ≠ v from fun h => hn (h ▸ hu)) _ _

/-- Orthogonality on the cube. -/
theorem orthogonal (R S : Finset V) :
    coeff (charFun R) S = if R = S then 1 else 0 := by
  by_cases h : R = S
  · subst R
    simp only [coeff,mul_self,uniformExpect_const,ite_true]
  rw [ite_eq_right h]
  by_cases hs : S ⊆ R
  · have hr : ¬ R ⊆ S := fun h' => h (Finset.Subset.antisymm h' hs)
    obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp hr
    have he : coeff (charFun R) S = coeff (charFun S) R :=
      congrArg uniformExpect (funext fun x => mul_comm _ _)
    rw [he]
    exact ignored hv fun x => by rw [charFun_flipAt,ite_eq_right hn]
  · obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp hs
    exact ignored hv fun x => by rw [charFun_flipAt,ite_eq_right hn]

/-- Summing over all characters yields the point mass kernel. -/
theorem delta (x y : V → Bool) :
    ∑ S : Finset V, charFun S x * charFun S y =
      if x = y then (Fintype.card (V → Bool) : ℝ) else 0 := by
  have he : (Finset.univ : Finset V).powerset = Finset.univ := by ext; simp
  rw [← he,← kernel]
  by_cases h : x = y
  · subst y
    have hs (b : Bool) : 1 + sgn b * sgn b = 2 := by cases b <;> norm_num
    simp only [hs,Finset.prod_const,Finset.card_univ,Fintype.card_fun,
      Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,ite_true]
  · rw [ite_eq_right h]
    obtain ⟨v,hv⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    revert hv
    cases x v <;> cases y v <;> norm_num

/-- Eq. (2.1) on the full register. -/
theorem inversion (f : (V → Bool) → ℝ) (x : V → Bool) :
    ∑ S, coeff f S * charFun S x = f x := by
  let n := (Fintype.card (V → Bool) : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ = (∑ S, ∑ y, f y * (charFun S y * charFun S x)) / n := by
      simp only [coeff,uniformExpect,div_mul_eq_mul_div,Finset.sum_mul,← mul_assoc,
        ← Finset.sum_div,n]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,delta,mul_ite,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
      exact mul_div_cancel_right₀ _ hn.ne'

/-- Eq. (2.1) restricted to the subsets of one declared scope. -/
theorem expansion (P : Predicate V) (x : V → Bool) :
    ∑ S ∈ P.scope.powerset, coeff P.val S * charFun S x = P.val x := by
  refine Eq.trans ?_ (inversion P.val x)
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hs => ?_
  rw [outside P (fun h => hs (Finset.mem_powerset.mpr h)),zero_mul]

end Qatlib.Papers.QAOACSP16.MainResults.Walsh
