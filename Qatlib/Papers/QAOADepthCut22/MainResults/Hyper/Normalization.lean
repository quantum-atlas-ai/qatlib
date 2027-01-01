/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Cancellation

@[expose] public section

/-!
# Exact normalization of the finite-degree hyperedge messages

This proves the analogue of Lemma 5 used in Eq. (8.18) of
arXiv:2110.14206v3 for all q ≥ 2. The path weights are complex,
so the argument uses a cancellation involution instead of positivity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {p : ℕ} (k : ℕ) (β γ : Fin p → ℝ) (D : ℕ)

/-- The finite message is invariant under simultaneous spin negation. -/
theorem message_neg (m : ℕ) (a : Bits p) :
    message k β γ D m (fun j => !(a j)) = message k β γ D m a := by
  cases m <;> simp only [message,attached_neg,neg_div,Real.cos_neg]

variable [NeZero k]

/-- At every level of Eq. (8.7), priming the parent leaves its
message unchanged. -/
theorem message_prime (m : ℕ) (a : Bits p) :
    message k β γ D m (prime a) = message k β γ D m a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    let g (x : ℝ) : ℂ := Real.cos (x / Real.sqrt D)
    have he (x : ℝ) : g (-x) = g x := by simp only [g,neg_div,Real.cos_neg]
    rw [message,message,truncate_children (k := k) β γ (prime a) ih g he,
      truncate_children (k := k) β γ a ih g he]
    simp only [prime_level]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [attached_prime γ a b (Finset.mem_filter.mp hb).2,he]

private theorem normalized (m : ℕ) :
    (∀ a, T a = 0 → message k β γ D m a = 1) ∧
    ∑ a, f β a * message k β γ D m a = 1 := by
  induction m with
  | zero => simp only [message,implies_true,true_and,mul_one,total]
  | succ m ih =>
    have ht (a : Bits p) (ha : T a = 0) : message k β γ D (m+1) a = 1 := by
      let g (x : ℝ) : ℂ := Real.cos (x / Real.sqrt D)
      have he (x : ℝ) : g (-x) = g x := by simp only [g,neg_div,Real.cos_neg]
      have hi := message_prime k β γ D m
      have hm := weight_sum k β ih.2
      have hh := truncate_children (k := k) β γ a hi (fun _ => (1:ℂ)) (fun _ => rfl)
      simp only [mul_one,hm] at hh
      rw [message,truncate_children (k := k) β γ a hi g he]
      suffices h : ∑ b : Paths p k with depth b ≤ T a,
          weight β (message k β γ D m) b * g (attached γ a b) = 1 by rw [h,one_pow]
      rw [hh]
      apply Finset.sum_congr rfl
      intro b hb
      have hd := (Finset.mem_filter.mp hb).2
      simp only [attached_zero γ ha (show depth b = 0 by omega),g,zero_div,
        Real.cos_zero,Complex.ofReal_one,mul_one]
    refine ⟨ht,?_⟩
    rw [truncate β _ 0 (fun a _ => message_prime k β γ D (m+1) a)]
    simp only [Nat.le_zero,symmetric_iff]
    rw [← symmetric_total β]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ht a ((symmetric_iff a).mpr (Finset.mem_filter.mp ha).2),mul_one]

/-- Symmetric parent paths receive the constant message one. -/
theorem message_symmetric (m : ℕ) {a : Bits p} (ha : InB0 a) :
    message k β γ D m a = 1 :=
  (normalized k β γ D m).1 a ((symmetric_iff a).mpr ha)

/-- The normalization required before taking the D-th power and the
large-degree limit in Eq. (8.18). -/
theorem message_total (m : ℕ) : ∑ a, f β a * message k β γ D m a = 1 :=
  (normalized k β γ D m).2

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
