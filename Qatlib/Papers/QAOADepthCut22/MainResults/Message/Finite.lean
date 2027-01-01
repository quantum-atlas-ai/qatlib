/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Interaction

@[expose] public section

/-!
# The finite-degree QAOA message iteration

Prove Lemmas 4–6 for Eq. (3.7). The involution argument does not
require an upper bound on the iteration index.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


variable (β γ : Fin p → ℝ) (D : ℕ)

/-- The cosine factor of a finite-degree message. -/
def kernel (a b : Bits p) : ℂ := Real.cos (dot (Gamma γ) a b / Real.sqrt D)

/-- An explicit unfolding of Eq. (3.7) at an arbitrary iteration. -/
theorem hd_step (m : ℕ) (a : Bits p) :
    HD β γ D (m+1) a = (∑ b, f β b * HD β γ D m b * kernel γ D a b)^D := rfl

/-- Removing an invariant tail gives Eq. (A.16). -/
theorem restrict_sum (h : Bits p → ℂ) (hi : ∀ b, h (prime b) = h b) (a : Bits p) :
    ∑ b, f β b * h b * kernel γ D a b =
      ∑ b with T b ≤ T a, f β b * h b * kernel γ D a b := by
  simp only [mul_assoc]
  apply truncate
  intro b hb
  rw [hi,kernel,kernel,dot_prime_right γ hb.le,neg_div,Real.cos_neg]

private theorem invariance (m : ℕ) :
    (∀ a, InB0 a → HD β γ D m a = 1) ∧
    (∀ a, HD β γ D m (prime a) = HD β γ D m a) := by
  induction m with
  | zero => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | succ m ih =>
    have he := restrict_sum β γ D _ ih.2
    constructor
    · intro a ha
      rw [hd_step,he,(symmetric_iff a).mpr ha]
      simp only [Nat.le_zero,symmetric_iff]
      have h : ∑ b with InB0 b, f β b * HD β γ D m b * kernel γ D a b = 1 := by
        refine Eq.trans ?_ (symmetric_total β)
        refine Finset.sum_congr rfl fun b hb => ?_
        have h₁ := (Finset.mem_filter.mp hb).2
        rw [ih.1 b h₁,kernel,dot_zero γ ha h₁,zero_div,Real.cos_zero,Complex.ofReal_one,
          mul_one,mul_one]
      rw [h,one_pow]
    · intro a
      rw [hd_step,hd_step,he,he a,prime_level]
      apply congrArg (· ^ D)
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [kernel,kernel,dot_prime γ (Finset.mem_filter.mp hb).2,neg_div,Real.cos_neg]

/-- Lemma 4 on B₀. -/
theorem hd_symmetric (m : ℕ) {a : Bits p} (ha : InB0 a) :
    HD β γ D m a = 1 := (invariance β γ D m).1 a ha

/-- Lemma 4 on the whole table. -/
theorem hd_prime (m : ℕ) (a : Bits p) : HD β γ D m (prime a) = HD β γ D m a :=
  (invariance β γ D m).2 a

/-- Lemma 5 and Eq. (4.22). -/
theorem hd_total (m : ℕ) : ∑ a, f β a * HD β γ D m a = 1 := by
  rw [truncate β _ 0 (fun _ _ => hd_prime β γ D m _)]
  simp only [Nat.le_zero,symmetric_iff]
  refine Eq.trans ?_ (symmetric_total β)
  exact Finset.sum_congr rfl fun a ha => by
    rw [hd_symmetric β γ D m (Finset.mem_filter.mp ha).2,mul_one]

/-- Lemma 6, reversal and conjugation. -/
theorem hd_reverse (m : ℕ) (a : Bits p) : HD β γ D m (rev a) = star (HD β γ D m a) := by
  induction m generalizing a with
  | zero => exact (star_one _).symm
  | succ m ih =>
    rw [hd_step,hd_step,star_pow,star_sum]
    apply congrArg (· ^ D)
    rw [← (reverseEquiv p).sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    change f β (rev b) * HD β γ D m (rev b) * kernel γ D (rev a) (rev b) = _
    rw [reverse_weight,ih,kernel,dot_reverse,neg_div,Real.cos_neg,kernel]
    simp only [star_mul',Complex.star_def,Complex.conj_ofReal]

/-- The finite message does not depend on the global choice of sign. -/
theorem hd_neg (m : ℕ) (a : Bits p) :
    HD β γ D m (fun j => !(a j)) = HD β γ D m a := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [hd_step,hd_step]
    simp only [kernel,dot_flip,neg_div,Real.cos_neg]

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
