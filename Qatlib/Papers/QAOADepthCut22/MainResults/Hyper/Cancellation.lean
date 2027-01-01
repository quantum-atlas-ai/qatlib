/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.LevelFlip
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation for the hyperedge message

For a fixed parent, paths above its last mismatch cancel in pairs.
On the remaining tuples the parent flip negates the phase. This
establishes the symmetry and normalization used in the limit from
Eq. (8.7) to Eq. (8.9) of arXiv:2110.14206v3.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {p k : ℕ}

/-- Pair the two sides of a hyperedge phase. -/
theorem attached_pairs (γ : Fin p → ℝ) (a : Bits p) (b : Paths p k) :
    attached γ a b = ∑ r, γ r * (spin (a (left r)) * product b (left r) -
      spin (a (right r)) * product b (right r)) := by
  rw [attached,sum_sites,center_angle,zero_mul,zero_add]
  exact Finset.sum_congr rfl fun r _ => by rw [(angles γ r).1,(angles γ r).2,neg_mul,mul_sub,sub_eq_add_neg]

/-- A symmetric parent and symmetric children have zero phase. -/
theorem attached_zero (γ : Fin p → ℝ) {a : Bits p} {b : Paths p k}
    (ha : T a = 0) (hb : depth b = 0) : attached γ a b = 0 := by
  rw [attached_pairs]
  exact Finset.sum_eq_zero fun r _ => by
    rw [matched a (show T a ≤ r.val by omega),product_matched b r (by omega),sub_self,mul_zero]

/-- The parent flip suffices when no child has a higher level. -/
theorem attached_prime (γ : Fin p → ℝ) (a : Bits p) (b : Paths p k)
    (h : depth b ≤ T a) : attached γ (prime a) b = -attached γ a b := by
  rw [attached_pairs,attached_pairs,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r.val < T a
  · simp only [prime_left,prime_right,ite_eq_left hr,spin_not]
    ring
  · simp only [prime_left,prime_right,ite_eq_right hr,matched a (r := r) (le_of_not_gt hr),
      product_matched b r (by omega),sub_self,mul_zero,neg_zero]

/-- Negating all bits in the parent negates the entire phase. -/
theorem attached_neg (γ : Fin p → ℝ) (a : Bits p) (b : Paths p k) :
    attached γ (fun i => !(a i)) b = -attached γ a b := by
  simp only [attached,spin_not,neg_mul,mul_neg,Finset.sum_neg_distrib]

variable [NeZero k]

/-- The selected child flip suffices on the complementary range. -/
theorem attached_toggle (γ : Fin p → ℝ) (a : Bits p) (b : Paths p k)
    (h : T a ≤ depth b) : attached γ a (toggle b) = -attached γ a b := by
  rw [attached_pairs,attached_pairs,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r.val < depth b
  · rw [(product_toggle b r hr).1,(product_toggle b r hr).2]
    ring
  · rw [matched a (show T a ≤ r.val by omega),
      product_matched (toggle b) r (by rw [same_depth];omega),
      product_matched b r (by omega),sub_self,sub_self,mul_zero,neg_zero]

/-- For any even kernel, all tuples with a child above the parent
level cancel, including tuples where several children share the maximum. -/
theorem truncate_children (β γ : Fin p → ℝ) (a : Bits p)
    {h : Bits p → ℂ} (hi : ∀ c, h (prime c) = h c)
    (g : ℝ → ℂ) (he : ∀ x, g (-x) = g x) :
    ∑ b : Paths p k, weight β h b * g (attached γ a b) =
    ∑ b : Paths p k with depth b ≤ T a, weight β h b * g (attached γ a b) := by
  let z (b : Paths p k) := weight β h b * g (attached γ a b)
  have hz : ∑ b with ¬ depth b ≤ T a, z b = 0 := by
    refine Finset.sum_involution (fun b _ => toggle b) ?_ ?_ ?_ ?_
    · intro b hb
      have ht := lt_of_not_ge (Finset.mem_filter.mp hb).2
      simp only [z,weight_toggle β hi ((Nat.zero_le _).trans_lt ht),attached_toggle γ a b ht.le,
        he,neg_mul,add_neg_cancel]
    · intro b hb _
      exact toggle_ne ((Nat.zero_le _).trans_lt (lt_of_not_ge (Finset.mem_filter.mp hb).2))
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [same_depth];exact (Finset.mem_filter.mp hb).2⟩
    · exact fun b _ => toggle_twice b
  have hh := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Paths p k))
    (fun b => depth b ≤ T a) z
  rw [hz,add_zero] at hh
  exact hh.symm

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
