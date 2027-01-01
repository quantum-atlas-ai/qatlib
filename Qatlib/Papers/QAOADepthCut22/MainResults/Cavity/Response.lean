/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Uniform
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Limit response of a marked vertex

Insert one external path into the limiting exponential functional.
The prime cancellation removes all levels above the cutoff once the
external level is at most one larger. The remaining response is the
stabilized tree message.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

/-- Second-order response of a centered unit-variance coupling. -/
def covariance (γ : Fin p → ℝ) (a b : Bits p) :=
  -(1/2:ℂ) * (dot (Gamma γ) a b : ℂ)^2

variable (β γ : Fin p → ℝ)

/-- Candidate limit for a general first-order boundary perturbation. -/
def response (t : ℕ) (d : Bits p → ℂ) :=
  Complex.exp (∑ b ∈ histories p t, weight β γ p b * d b)

theorem response_add (t : ℕ) (d e : Bits p → ℂ) :
    response β γ t (fun b => d b + e b) = response β γ t d * response β γ t e := by
  simp only [response,mul_add,Finset.sum_add_distrib,Complex.exp_add]

theorem response_zero (d : Bits p → ℂ) :
    response β γ 0 d = Complex.exp (∑ b ∈ histories p 0, f β b * d b) := by
  unfold response
  apply congrArg Complex.exp
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [at_zero] at hb
  rw [weight,H_symmetric β γ p (Finset.mem_filter.mp hb).2,mul_one]

/-- At one level past the cutoff, an external vertex produces exactly
the fixed message. This is a consequence of the recursion. -/
theorem response_vertex {t : ℕ} {a : Bits p} (ha : T a ≤ t+1) :
    response β γ t (covariance γ a) = H β γ p a := by
  let v (b : Bits p) := H β γ p b * (dot (Gamma γ) a b : ℂ)^2
  have hv (b : Bits p) (hb : t < T b) : v (prime b) = v b := by
    have h : T a ≤ T b := by omega
    simp only [v,H_prime,dot_prime_right γ h,Complex.ofReal_neg,neg_sq]
  refine Eq.trans ?_ (H_stable β γ ((depth_bound a).trans (Nat.le_succ p)) (depth_bound a))
  rw [H,response]
  apply congrArg Complex.exp
  have hs := truncate β v t hv
  simp only [v,← mul_assoc] at hs
  rw [hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [weight,covariance]
  ring

/-- The contribution of one marked top-level vertex to the limit. -/
def upperTerm (t : ℕ) (d : Bits p → ℂ) :=
  ∑ a ∈ shell p t, weight β γ p a * d a

theorem response_step (t : ℕ) (d : Bits p → ℂ) :
    response β γ (t+1) d = response β γ t d * Complex.exp (upperTerm β γ t d) := by
  rw [response,stack,Finset.sum_union (separate p t),add_comm,Complex.exp_add]
  rfl

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
