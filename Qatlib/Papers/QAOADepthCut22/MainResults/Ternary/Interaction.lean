/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Pairing
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real and imaginary fields in the triangular formula

In Eq. (A.33) a later unequal pair induces either an imaginary phase
on an earlier equal pair or a real exponent on an earlier unequal
pair. A later equal pair contributes neither field.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message

/-- Angles and previously determined matrix elements. A prefix of
length t uses only indices less than t. -/
structure Input where
  /-- Mixer angle. -/
  beta : ℕ → ℝ
  /-- Phase angle. -/
  gamma : ℕ → ℝ
  /-- Previously determined upper triangle, with row index first. -/
  matrix : ℕ → ℕ → ℂ

namespace Input

variable (P : Input)

/-- Diagonal and directed interaction factors of Eq. (A.33). -/
def chain : Chain where
  angle := P.beta
  single i x := Complex.exp (-((P.gamma i:ℂ)^2 * (1 - zz x.1 x.2)))
  link i j x b := Complex.exp (-((P.gamma i:ℂ) * (P.gamma j:ℂ) *
    (P.matrix i j * spin x.1 - star (P.matrix i j) * spin x.2) *
    (spin b - spin (!b))))

theorem single_equal (j : ℕ) (b : Bool) : P.chain.single j (b,b) = 1 := by
  simp [chain,zz_same]

variable {p : ℕ} (β γ : Fin p → ℝ) (M : Fin p → Fin p → ℂ)

/-- Agreement with all inputs visible at the prescribed length. -/
def agreesWith : Prop :=
  (∀ i : Fin p, P.beta i = β i) ∧ (∀ i : Fin p, P.gamma i = γ i) ∧
    ∀ i j : Fin p, i < j → P.matrix i j = M i j

variable {P β γ M}

/-- The half-difference selects exactly the interaction of Eq. (A.33). -/
theorem edge_eq (h : P.agreesWith β γ M) (a : Bits p) (i j : Fin p) (hij : i < j) :
    P.chain.edge i j (slice a i) (key (slice a j)) =
      Complex.exp (-coupling γ a M i j) := by
  have check (x y : Bool) : P.chain.edge i j (slice a i) (key (x,y)) =
      Complex.exp (-((γ i : ℂ)*(γ j : ℂ)*(M i j * spin (a (left i)) -
        star (M i j) * spin (a (right i))) * (spin x - spin y))) := by
    cases x <;> cases y <;> simp [key,Chain.edge,chain,slice,h.2.1,h.2.2 i j hij]
  exact check _ _

private theorem product_eq (h : P.agreesWith β γ M) (a : Bits p) (i : Fin p) :
    (∏ j : Fin p, if j < i then P.chain.edge j i (slice a j) (key (slice a i)) else 1) =
      Complex.exp (-(∑ j with j < i, coupling γ a M j i)) := by
  rw [← Finset.prod_filter,← Finset.sum_neg_distrib, Complex.exp_sum]
  exact Finset.prod_congr rfl fun j hj => edge_eq h a j i (Finset.mem_filter.mp hj).2

/-- The unrestricted paired chain times the normalization is the original
placed weight, with the same interaction and phase signs. -/
theorem path_eq (h : P.agreesWith β γ M) (a : Bits p) :
    P.chain.path p (word a) * (1/2:ℂ) = placedWeight β γ M a := by
  have hm (i : Fin p) : mix (P.chain.angle i) (word a i.castSucc) (word a i.succ) =
      Message.pair β a i := by
    change mix (P.beta i) _ _ = _
    rw [h.1,word_mix]
  have hd (i : Fin p) : P.chain.single i (slice a i) = Complex.exp (-diagonal γ a i) := by
    simp only [chain,h.2.1,diagonal,slice]
  rw [Chain.path,placedWeight,paired,exponent,sub_eq_add_neg,Complex.exp_add]
  simp only [hm]
  simp only [word_old,hd,product_eq h, Finset.prod_mul_distrib]
  simp only [← Complex.exp_sum,Finset.sum_neg_distrib]
  ring

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
