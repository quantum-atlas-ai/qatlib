/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Mass
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Layerwise symmetries of the spin interaction

At every layer beyond both mismatch levels the two terms of the
interaction cancel. This is the cutoff used in Eqs. (A.14)–(A.15).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


theorem sgn_symm (x y : Bool) : sgn x y = sgn y x := by simp [sgn,eq_comm]

theorem sgn_flip (x y : Bool) : sgn (!x) y = -sgn x y := by
  cases x <;> cases y <;> simp [sgn]

/-- One term of the interaction after pairing opposite coordinates. -/
def layer (γ : Fin p → ℝ) (a b : Bits p) (r : Fin p) :=
  γ r * (sgn (a (left r)) (b (left r)) - sgn (a (right r)) (b (right r)))

theorem dot_layers (γ : Fin p → ℝ) (a b : Bits p) :
    dot (Gamma γ) a b = ∑ r, layer γ a b r := by
  rw [dot,sum_sites,center_angle,zero_mul,zero_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(angles γ r).1,(angles γ r).2,layer,mul_sub,neg_mul,sub_eq_add_neg]

theorem dot_comm (γ : Fin p → ℝ) (a b : Bits p) : dot (Gamma γ) a b = dot (Gamma γ) b a := by
  rw [dot,dot]
  exact Finset.sum_congr rfl fun i _ => congrArg (Gamma γ i * ·) (sgn_symm _ _)

theorem dot_reverse (γ : Fin p → ℝ) (a b : Bits p) :
    dot (Gamma γ) (rev a) (rev b) = -dot (Gamma γ) a b := by
  rw [dot_layers,dot_layers,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [layer,reverse_left,reverse_right]
  ring

theorem dot_flip (γ : Fin p → ℝ) (a b : Bits p) :
    dot (Gamma γ) (fun i => !(a i)) b = -dot (Gamma γ) a b := by
  simp only [dot,sgn_flip,mul_neg,Finset.sum_neg_distrib]

theorem layer_zero (γ : Fin p → ℝ) {a b : Bits p} {r : Fin p}
    (ha : T a ≤ r.val) (hb : T b ≤ r.val) : layer γ a b r = 0 := by
  rw [layer,matched a ha,matched b hb,sub_self,mul_zero]

/-- Eq. (A.14), with the sum explicitly restricted to the active pairs. -/
theorem cutoff (γ : Fin p → ℝ) (a b : Bits p) :
    dot (Gamma γ) a b = ∑ r : Fin p with r.val < max (T a) (T b), layer γ a b r := by
  rw [dot_layers,Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  · rfl
  next h =>
    obtain ⟨ha,hb⟩ := max_le_iff.mp (le_of_not_gt h)
    exact layer_zero γ ha hb

theorem dot_zero (γ : Fin p → ℝ) {a b : Bits p} (ha : InB0 a) (hb : InB0 b) :
    dot (Gamma γ) a b = 0 := by
  rw [cutoff, (symmetric_iff a).mpr ha, (symmetric_iff b).mpr hb]
  simp

/-- Eq. (A.15), with the larger-level argument on the left. -/
theorem dot_prime (γ : Fin p → ℝ) {a b : Bits p} (h : T b ≤ T a) :
    dot (Gamma γ) (prime a) b = -dot (Gamma γ) a b := by
  rw [dot_layers,dot_layers,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases ht : r.val < T a
  · simp only [layer,prime_left,prime_right,ite_eq_left ht,sgn_flip]
    ring
  · have ha := le_of_not_gt ht
    rw [layer_zero γ (by rw [prime_level];exact ha) (h.trans ha),layer_zero γ ha (h.trans ha),
      neg_zero]

theorem dot_prime_right (γ : Fin p → ℝ) {a b : Bits p} (h : T a ≤ T b) :
    dot (Gamma γ) a (prime b) = -dot (Gamma γ) a b := by
  rw [dot_comm,dot_prime γ h,dot_comm γ b a]

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
