/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.PairedSites

@[expose] public section

/-!
# The last mismatched pair in Appendix A

The prime operation in Eq. (A.4) flips complete pairs up to and
including the last mismatch. It preserves the level and is its own
inverse. No positive depth assumption is needed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


/-- A cutoff is above the level exactly when all subsequent pairs agree. -/
theorem level_le (a : Bits p) (t : ℕ) :
    T a ≤ t ↔ ∀ r : Fin p, t ≤ r.val → a (left r) = a (right r) := by
  unfold T
  rw [Finset.sup_le_iff]
  constructor
  · intro h r hr
    have he := h r (Finset.mem_univ r)
    by_contra hn
    change (if a (left r) ≠ a (right r) then r.val + 1 else 0) ≤ t at he
    rw [ite_eq_left (show a (left r) ≠ a (right r) from hn)] at he
    omega
  · intro h r _
    change (if a (left r) ≠ a (right r) then r.val+1 else 0) ≤ _
    split
    next hn => exact Nat.succ_le_of_lt (lt_of_not_ge fun ht => hn (h r ht))
    exact Nat.zero_le _

theorem depth_bound (a : Bits p) : T a ≤ p := by
  exact (level_le a p).mpr fun r hr => (Nat.not_le_of_gt r.isLt hr).elim

theorem symmetric_iff (a : Bits p) : T a = 0 ↔ InB0 a := by
  rw [← Nat.le_zero,level_le]
  exact ⟨fun h i => h i (Nat.zero_le _),fun h i _ => h i⟩

theorem matched (a : Bits p) {r : Fin p} (hr : T a ≤ r.val) : a (left r) = a (right r) :=
  (level_le a _).mp le_rfl r hr

/-- A positive level is attained by a mismatch. -/
theorem mismatch (a : Bits p) {r : Fin p} (hr : T a = r.val + 1) :
    a (left r) ≠ a (right r) := by
  intro he
  have h : T a ≤ r.val := by
    apply (level_le a _).mpr
    intro s hs
    rcases hs.eq_or_lt with h|h
    · rwa [← Fin.ext h]
    · exact matched a (by omega)
  omega

private theorem neg_bit (b : Bool) : (b == false) = !b := by cases b <;> rfl

theorem prime_left (a : Bits p) (r : Fin p) :
    prime a (left r) = if r.val < T a then !(a (left r)) else a (left r) := by
  have h := depth_bound a
  simp only [prime,flips,left,neg_bit,Bool.or_eq_true]
  by_cases hl : r.val < T a <;> simp [hl,show ¬ 2*p+1-T a ≤ r.val by omega]

theorem prime_right (a : Bits p) (r : Fin p) :
    prime a (right r) = if r.val < T a then !(a (right r)) else a (right r) := by
  have h := depth_bound a
  simp only [prime,flips,right,neg_bit,Bool.or_eq_true]
  simp [show ¬ 2*p-r.val < T a by omega, show 2*p+1-T a ≤ 2*p-r.val ↔ r.val < T a by omega]

theorem prime_middle (a : Bits p) : prime a (middle p) = a (middle p) := by
  have h := depth_bound a
  simp [prime,flips,middle,not_lt.mpr h, show ¬ 2*p+1-T a ≤ p by omega]

theorem prime_level (a : Bits p) : T (prime a) = T a := by
  have he (t : ℕ) : T (prime a) ≤ t ↔ T a ≤ t := by
    simp only [level_le,prime_left,prime_right]
    apply forall_congr'
    intro r
    split <;> simp
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem prime_twice (a : Bits p) : prime (prime a) = a := by
  funext i
  simp only [prime,prime_level,neg_bit]
  split <;> simp

/-- The pairing used to cancel all nonsymmetric paths. -/
def primeEquiv (p : ℕ) : Bits p ≃ Bits p := ⟨prime,prime,prime_twice,prime_twice⟩

theorem reverse_level (a : Bits p) : T (rev a) = T a := by
  have he (t : ℕ) : T (rev a) ≤ t ↔ T a ≤ t := by
    simp only [level_le,reverse_left,reverse_right]
    exact forall_congr' fun _ => forall_congr' fun _ => eq_comm
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
