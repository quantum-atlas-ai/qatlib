/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Edges
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The prime and reversal identities for the path weight

In Eq. (A.9) the sign change comes from a single pair of edges. Its
outer bits differ and its inward bits are equal. All other pairs have
either both their endpoints flipped or both endpoints unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


theorem q_flip (θ : ℝ) (x y : Bool) : q θ (!x) (!y) = q θ x y := by
  simp [q]

theorem q_adjoint (θ : ℝ) (x y : Bool) : q (-θ) y x = star (q θ x y) := by
  by_cases h : x = y
  · subst y
    simp [q,-Complex.ofReal_cos]
  · simp [q,h,Ne.symm h,-Complex.ofReal_sin]

private theorem switch (θ : ℝ) {x y : Bool} (z : Bool) (h : x ≠ y) :
    q θ (!x) z * q (-θ) z (!y) = -(q θ x z * q (-θ) z y) := by
  cases x <;> cases y <;> cases z <;> simp_all [q] <;> ring

/-- The sign change at the unique boundary. No division is needed. -/
theorem pair_prime (β : Fin p → ℝ) (a : Bits p) (r : Fin p) :
    pair β (prime a) r = if T a = r.val + 1 then -pair β a r else pair β a r := by
  simp only [pair,prime_left,prime_right,(inner_prime a r).1,(inner_prime a r).2]
  by_cases h : T a = r.val+1
  · simp only [ite_eq_left h,inner_matched a h.le,ite_eq_left (show r.val < T a by omega),
      ite_eq_right (show ¬ r.val+1 < T a by omega)]
    exact switch _ _ (mismatch a h)
  by_cases hs : r.val+1 < T a
  · simp [hs,h,show r.val < T a by omega,q_flip]
  · simp [hs,h,show ¬ r.val < T a by omega]

/-- Appendix A, Lemma 1. -/
theorem prime_weight (β : Fin p → ℝ) {a : Bits p} (ha : ¬ InB0 a) :
    f β (prime a) = -f β a := by
  have hp : T a ≠ 0 := mt (symmetric_iff a).mp ha
  have hb := depth_bound a
  let r : Fin p := ⟨T a - 1,by omega⟩
  have hr : T a = r.val + 1 := by simp [r];omega
  have he : ∏ i ∈ Finset.univ.erase r, pair β (prime a) i =
      ∏ i ∈ Finset.univ.erase r, pair β a i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [pair_prime,ite_eq_right (show T a ≠ i.val + 1 from fun h =>
      (Finset.mem_erase.mp hi).1 (Fin.ext (by omega)))]
  rw [paired,paired,← Finset.mul_prod_erase _ (pair β (prime a)) (Finset.mem_univ r),
    ← Finset.mul_prod_erase _ (pair β a) (Finset.mem_univ r),he,pair_prime,ite_eq_left hr,
    neg_mul,mul_neg]

/-- Reversal gives the conjugate product at each fixed layer. -/
theorem pair_reverse (β : Fin p → ℝ) (a : Bits p) (r : Fin p) :
    pair β (rev a) r = star (pair β a r) := by
  have h : q (β r) (a (right r)) (a (innerRight r)) =
      star (q (-β r) (a (innerRight r)) (a (right r))) := by
    rw [q_adjoint,star_star]
  rw [pair,pair,reverse_left,reverse_right,(inner_reverse a r).1,(inner_reverse a r).2,
    star_mul,h,q_adjoint (β r) (a (left r)) (a (innerLeft r))]

/-- Appendix A, Lemma 2. -/
theorem reverse_weight (β : Fin p → ℝ) (a : Bits p) : f β (rev a) = star (f β a) := by
  rw [paired,paired,star_mul,star_prod]
  simp only [pair_reverse]
  simp [mul_comm]

/-- Simultaneously changing every spin leaves each path entry unchanged. -/
theorem neg_weight (β : Fin p → ℝ) (a : Bits p) : f β (fun i => !(a i)) = f β a := by
  simp only [f,q_flip]

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
