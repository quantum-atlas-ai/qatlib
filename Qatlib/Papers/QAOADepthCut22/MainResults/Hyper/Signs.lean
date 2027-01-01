/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Normalization
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed paths at one hyperedge

Changing the sign of one child path at all times preserves its
weight. This eliminates the sine term in each incoming message
and the cosine term in the signed central observable. Each
hyperedge may have either sign as in Section 8.1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {p k : ℕ}

/-- The two couplings of Eq. (8.1), encoded by their signs. -/
def signedKernel (s : Bool) (x : ℝ) : ℂ :=
  Complex.exp ((spin s * x : ℝ) * Complex.I)

/-- Average of the two phase choices. -/
theorem kernel_sum (s : Bool) (x : ℝ) :
    signedKernel s x + signedKernel s (-x) = 2 * (Real.cos x : ℂ) := by
  simp only [signedKernel,Complex.exp_ofReal_mul_I]
  cases s <;> simp [spin] <;> ring

/-- Difference with the central coupling included. -/
theorem kernel_difference (s : Bool) (x : ℝ) :
    (spin s : ℂ) * (signedKernel s x - signedKernel s (-x)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
  simp only [signedKernel,Complex.exp_ofReal_mul_I]
  cases s <;> simp [spin] <;> ring

/-- Invert one complete path, including the readout coordinate. -/
def invert (i : Fin k) : Paths p k ≃ Paths p k where
  toFun b := change b i (fun j => !(b i j))
  invFun b := change b i (fun j => !(b i j))
  left_inv b := by
    funext u j
    by_cases e : u = i <;> simp [change,e]
  right_inv b := by
    funext u j
    by_cases e : u = i <;> simp [change,e]

/-- One inverted path reverses the full product. -/
theorem product_invert (b : Paths p k) (i : Fin k) (j : Pos p) :
    product (invert i b) j = -product b j :=
  negated_product (fun a => spin (a j)) b i
    (a := fun r => !(b i r)) (spin_not _)

/-- Phase reversal on the central edge. -/
theorem phase_invert (γ : Fin p → ℝ) (b : Paths p k) (i : Fin k) :
    phase γ (invert i b) = -phase γ b := by
  simp only [phase,product_invert,mul_neg,Finset.sum_neg_distrib]

/-- Phase reversal with the parent fixed. -/
theorem attached_invert (γ : Fin p → ℝ) (a : Bits p) (b : Paths p k) (i : Fin k) :
    attached γ a (invert i b) = -attached γ a b := by
  simp only [attached,product_invert,mul_neg,Finset.sum_neg_distrib]

/-- The path weight and its incoming messages are jointly invariant. -/
theorem weight_invert (β γ : Fin p → ℝ) (d D m : ℕ) (b : Paths p k) (i : Fin k) :
    weight β (message d β γ D m) (invert i b) = weight β (message d β γ D m) b := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp only [e,invert,Equiv.coe_fn_mk,change,Function.update_self,neg_weight,message_neg]
  · simp only [invert,Equiv.coe_fn_mk,change,Function.update_of_ne e]

/-- Pair a sum with the image under a permutation. -/
theorem average_sum {α : Type} [Fintype α] (e : α ≃ α) (u v : α → ℂ)
    (h : ∀ x, u x + u (e x) = 2 * v x) :
    ∑ x, u x = ∑ x, v x := by
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => rhs; rw [← e.sum_comp u]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => h x

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
