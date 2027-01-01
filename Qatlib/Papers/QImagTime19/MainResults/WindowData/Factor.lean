/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterWindow.Marginal
public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Input
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reducing the ordered path computation to the actual physical window
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowData

open Matrix Finset LocalSupport LocalFilter
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (endpoint endpoint_zero endpoint_succ pairSum pairSum_eq)

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J]
  [DecidableEq I] [DecidableEq E] [DecidableEq J]
  {e : I ≃ E × J} {G : ℕ → Matrix I I ℂ} {F : ℕ → Matrix J J ℂ}
  {x : I → ℂ} {y : E → ℂ} {z : J → ℂ}

omit [DecidableEq I] [DecidableEq J] in
private theorem dot (e : I ≃ E × J) (M : Matrix J J ℂ)
    {x : I → ℂ} {y : E → ℂ} {z : J → ℂ}
    (hx : ∀ i j, x (e.symm (i,j)) = y i * z j) (i : E) (j : J) :
    ∑ a, lift e M (e.symm (i,j)) a * x a = y i * ∑ b, M j b * z b := by
  rw [←e.symm.sum_comp,Fintype.sum_prod_type]
  simp only [lift,Matrix.of_apply,Equiv.apply_symm_apply,hx,ite_mul,zero_mul,
    sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,ite_true,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

/-- With all retained interactions inside the region, the outside
amplitudes stay fixed throughout the entire unnormalized evolution. -/
theorem split_endpoint (hg : ∀ j, G j = lift e (F j))
    (hx : ∀ i j, x (e.symm (i,j)) = y i * z j) (L : ℕ) (i : E) (j : J) :
    endpoint G x L (e.symm (i,j)) = y i * endpoint F z L j := by
  induction L generalizing i j with
  | zero => rw [endpoint_zero,endpoint_zero,hx]
  | succ L ih =>
    rw [endpoint_succ,endpoint_succ,hg L]
    exact dot e _ ih _ _

theorem split_pair (hg : ∀ j, G j = lift e (F j))
    (hx : ∀ i j, x (e.symm (i,j)) = y i * z j) (L : ℕ) (M : Matrix J J ℂ) :
    pairSum G x L (lift e M) = (∑ i, conj (y i) * y i)*pairSum F z L M := by
  have he := split_endpoint hg hx L
  rw [pairSum_eq,pairSum_eq,←e.symm.sum_comp,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [he,dot e M he,map_mul]
  ring

/-- The outside norm disappears in the measured ratio. The local
denominator is nonzero whenever the full one is. -/
theorem local_ratio (hg : ∀ j, G j = lift e (F j))
    (hx : ∀ i j, x (e.symm (i,j)) = y i * z j) (L : ℕ) (M : Matrix J J ℂ)
    (hn : pairSum G x L 1 ≠ 0) :
    pairSum F z L 1 ≠ 0 ∧
      pairSum F z L M / pairSum F z L 1 = pairSum G x L (lift e M) / pairSum G x L 1 := by
  have he := split_pair hg hx L 1
  rw [lift_one] at he
  rw [he] at hn
  refine ⟨right_ne_zero_of_mul hn,?_⟩
  rw [split_pair hg hx,he,mul_div_mul_left _ _ (left_ne_zero_of_mul hn)]

end Qatlib.Papers.QImagTime19.MainResults.WindowData
