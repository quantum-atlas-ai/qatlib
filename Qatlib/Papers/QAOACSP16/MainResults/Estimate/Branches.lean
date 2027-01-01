/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonality of readout and unselected terms

Projecting the linear response against the measured character
removes it exactly unless the measured support is the one selected
at the marked clause. This uses no uniqueness of supports across
clauses.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Estimate

open Readout PredicateFour.Typicality PredicateFour.CSPModel

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m : ℕ}

/-- Exact cancellation of the projected linear response on any
different readout support. -/
theorem project_response (S T : Finset V) (z : ℂ) :
    mean uniformCube (fun x => (charFun S x : ℂ) * (z * charFun T x)) =
      if S = T then z else 0 := by
  have he : (fun x => (charFun S x : ℂ) * (z * charFun T x)) =
      fun x => z * (↑(charFun S x * charFun T x) : ℂ) := by
    funext x
    push_cast
    ring
  rw [he,mean_mul,register_real,show uniformExpect (fun x => charFun S x * charFun T x) =
    Walsh.coeff (charFun S) T from rfl,Walsh.orthogonal]
  split <;> simp

/-- First-order part at a single choice of flipped sites. -/
def main (A : Drive V P m) (u : Fin m) (b : P → ℝ) (γ : ℝ) (S F : Finset V) :=
  if S = A.support u ∧ u ∈ A.crossed F then response A u b γ (A.rest u F) else 0

variable [DecidableEq P] {A : Drive V P m} {b : P → ℝ} {γ : ℝ} {u : Fin m}

/-- Finite error for a single choice of mixer terms. -/
theorem branch_error (ha : A.bounded) (hc : A.centered)
    (hb : ∀ p, |b p| ≤ 1) (hz : (A.law u).expect b = 0)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (S F : Finset V) :
    ‖A.branch u b γ S F - main A u b γ S F‖ ≤ γ^2 + (A.rest u F).card * γ^4 := by
  rw [Drive.branch_eq A u _ _ hz]
  by_cases h : u ∈ A.crossed F
  · rw [main]
    simp only [h,ite_true,and_true]
    rw [← project_response]
    refine mean_error _ fun x => ?_
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,Walsh.abs_char,one_mul]
    exact product_response ha hc hb hz hγ hγ' _ _
  · simp only [main,h,ite_false,zero_mul,mul_zero,mean_const,and_false,sub_zero,norm_zero]
    positivity

omit [Fintype V] [DecidableEq P] in
/-- Counting the touched clauses gives a quadratic total error
when Dγ² is bounded by one. -/
theorem error_size {D k : ℕ} (hd : A.degree (D+1)) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hs : D * γ^2 ≤ 1) (u : Fin m) {F : Finset V} (hf : F.card ≤ k) :
    γ^2 + (A.rest u F).card * γ^4 ≤ (1 + 2*(k:ℝ)) * γ^2 := by
  have hn : ((A.rest u F).card : ℝ) ≤ (k:ℝ) * ((D:ℝ)+1) := by
    exact_mod_cast (A.rest_size hd u F).trans (Nat.mul_le_mul_right _ hf)
  have hm : (D+1:ℝ) * γ^2 ≤ 2 := by nlinarith
  have ht := mul_le_mul_of_nonneg_left hm (show 0 ≤ (k:ℝ)*γ^2 by positivity)
  nlinarith only [ht,mul_le_mul_of_nonneg_right hn (pow_nonneg hγ 4)]

omit [Fintype V] [DecidableEq V] [DecidableEq P] in
/-- Modulus of a mixer coefficient before summing the subsets. -/
theorem weight_abs (β : ℝ) (S F : Finset V) :
    ‖weight β S F‖ =
      |Real.cos (2*β)|^(S.card-F.card) * |Real.sin (2*β)|^F.card := by
  simp only [weight,norm_mul,norm_pow,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs]

omit [Fintype V] [DecidableEq V] [DecidableEq P] in
/-- Every mixer coefficient has modulus at most one. -/
theorem weight_unit (β : ℝ) (S F : Finset V) : ‖weight β S F‖ ≤ 1 := by
  rw [weight_abs]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))).trans
      (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))

/-- Error bound for the full measured monomial, uniform over all
mixer angles and all other constraints. -/
theorem contribution_error {D k : ℕ} (ha : A.bounded) (hc : A.centered)
    (hd : A.degree (D+1)) (hb : ∀ p, |b p| ≤ 1) (hz : (A.law u).expect b = 0)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hs : D * γ^2 ≤ 1)
    {S : Finset V} (hS : S.card ≤ k) (β : ℝ) :
    ‖(A.contribution u b γ S β : ℂ) -
      ∑ F ∈ S.powerset, weight β S F * main A u b γ S F‖ ≤
      (2:ℝ)^k * ((1+2*(k:ℝ)) * γ^2) := by
  rw [Drive.contribution_eq,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _F ∈ S.powerset, (1 + 2*(k:ℝ)) * γ^2 := by
      refine Finset.sum_le_sum fun F hF => ?_
      rw [← mul_sub,norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (weight_unit _ _ _)).trans ?_
      exact (branch_error ha hc hb hz hγ hγ' S F).trans
        (error_size hd hγ hγ' hs u ((Finset.card_le_card (Finset.mem_powerset.mp hF)).trans hS))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) (by positivity)

/-- With γ = 1/√D each nonselected nonconstant readout is O(1/D),
including proper supports in the appendix. -/
theorem other {D k : ℕ} (ha : A.bounded) (hc : A.centered)
    (hd : A.degree (D+1)) (hb : ∀ p, |b p| ≤ 1) (hz : (A.law u).expect b = 0)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hs : D * γ^2 ≤ 1)
    {S : Finset V} (hS : S.card ≤ k) (hne : S ≠ A.support u) (β : ℝ) :
    |A.contribution u b γ S β| ≤ (2:ℝ)^k * ((1+2*(k:ℝ)) * γ^2) := by
  simpa only [main,hne,false_and,ite_false,mul_zero,Finset.sum_const_zero,sub_zero,
    Complex.norm_real,Real.norm_eq_abs] using contribution_error ha hc hd hb hz hγ hγ' hs hS β

end Qatlib.Papers.QAOACSP16.MainResults.Estimate
