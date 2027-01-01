/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.DegreeLimit
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.DegreeStep
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A growing cutoff for the hypergraph limit iteration

Truncate entire path tuples before expanding the quadratic form.
A child of level at least the parent's flips the sign of the phase,
even at equality of levels. Thus to compute messages through level
t+1, one only needs moments of the earlier messages on levels ≤ t.
This yields a streamed variant of the placement method in Appendix A.4.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Filter Topology

variable {p : ℕ} (k : ℕ) [NeZero k] (β γ : Fin p → ℝ)

/-- Drop every path beyond level t. -/
def trim (t : ℕ) (u : Bits p → ℂ) (a : Bits p) := if T a ≤ t then u a else 0

/-- The limiting path table inherits the prime symmetry of finite
messages, for arbitrary fixed depth and iteration count. -/
theorem limiting_prime (m : ℕ) (a : Bits p) :
    limiting k β γ m (prime a) = limiting k β γ m a := by
  have h := message_limit k β γ m (prime a)
  simp only [message_prime] at h
  exact tendsto_nhds_unique h (message_limit k β γ m a)

omit [NeZero k] in
/-- Truncation of each path weight is equivalent to truncating the
tuple at the largest of its levels. -/
theorem weight_trim (t : ℕ) (u : Bits p → ℂ) (b : Paths p k) :
    weight β (trim t u) b = if depth b ≤ t then weight β u b else 0 := by
  by_cases hb : depth b ≤ t
  · rw [ite_eq_left hb]
    exact Finset.prod_congr rfl fun i _ => by simp only [trim,ite_eq_left ((le_depth b i).trans hb)]
  · rw [ite_eq_right hb]
    obtain ⟨i,hi⟩ : ∃ i, ¬T (b i) ≤ t := by
      by_contra! h
      exact hb (Finset.sup_le fun i _ => h i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [trim,hi])

/-- When the parent has level at most t+1, all child tuples with
maximal level above t cancel in the second moment. -/
theorem quadratic_trim (t : ℕ) (u : Bits p → ℂ) (hi : ∀ a, u (prime a) = u a)
    {a : Bits p} (ha : T a ≤ t+1) :
    ∑ b : Paths p k, weight β (trim t u) b * (attached γ a b : ℂ)^2 =
    ∑ b : Paths p k, weight β u b * (attached γ a b : ℂ)^2 := by
  let v (b : Paths p k) := weight β u b * (attached γ a b : ℂ)^2
  have h : ∑ b with ¬depth b ≤ t, v b = 0 := by
    refine Finset.sum_involution (fun b _ => toggle b) ?_ ?_ ?_ ?_
    · intro b hb
      have hh := (Finset.mem_filter.mp hb).2
      simp only [v,weight_toggle β hi (show 0 < depth b by omega),
        attached_toggle γ a b (by omega),Complex.ofReal_neg,neg_sq,neg_mul,add_neg_cancel]
    · intro b hb _
      exact toggle_ne (Nat.zero_le t |>.trans_lt (lt_of_not_ge (Finset.mem_filter.mp hb).2))
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [same_depth];exact (Finset.mem_filter.mp hb).2⟩
    · exact fun b _ => toggle_twice b
  have he := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Paths p k))
    (fun b => depth b ≤ t) v
  rw [h,add_zero,Finset.sum_filter] at he
  simpa only [weight_trim,ite_mul,zero_mul,v] using he

/-- Matrix accumulator used after t passes. -/
def prefixMatrix (t : ℕ) : Message.Loops.Square p :=
  moment β (trim t (limiting k β γ t))

/-- The exponential at a retained path uses only the previous
truncated matrix, with the prescribed entrywise powers. -/
theorem prefix_update {t : ℕ} {a : Bits p} (ha : T a ≤ t+1) :
    Complex.exp (exponent k γ (prefixMatrix k β γ t) a) =
      limiting k β γ (t+1) a := by
  rw [prefixMatrix,← quadratic,quadratic_trim k β γ t _ (limiting_prime k β γ t) ha,
    quadratic,limiting_moment,limiting]

omit [NeZero k] in
/-- The last accumulator contains all the entries of Eq. (8.9). -/
theorem prefix_final : prefixMatrix k β γ p = correlation k β γ p := by
  have h : trim p (limiting k β γ p) = limiting k β γ p := by
    funext a
    simp only [trim,ite_eq_left (Message.depth_bound a)]
  rw [prefixMatrix,h,limiting_moment]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
