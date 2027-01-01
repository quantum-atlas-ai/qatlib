/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.PathCode
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact visit counts for the placement pass

The geometric sum includes the final center pass and excludes the
empty column zero. In particular depth zero costs no visits.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


theorem zero_count : (Finset.univ.filter (fun a : Bits p => InB0 a)).card = 2^(p+1) := by
  simpa only [histories,Nat.le_zero,symmetric_iff,add_zero] using
    paths (Nat.zero_le p)

theorem level_count {t : ℕ} (h : t < p) :
    (Finset.univ.filter (fun a : Bits p => T a = t+1)).card = 2^(p+(t+1)) := by
  have hp : histories p t ⊆ histories p (t+1) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.trans
      (Nat.le_succ _)⟩
  have he : Finset.univ.filter (fun a : Bits p => T a = t+1) =
      histories p (t+1) \ histories p t := by
    ext a
    simp only [histories,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  rw [he,Finset.card_sdiff_of_subset hp,paths h,paths h.le,Nat.add_assoc p t,
    pow_succ (2:ℕ) (p+(t+1))]
  omega

/-- Total visits in the first n passes at fixed depth p. -/
def visits (p n : ℕ) := ∑ u ∈ Finset.range n, (histories p (u+1)).card

theorem visits_exact {n : ℕ} (h : n ≤ p) :
    visits p n + 2^(p+2) = 2^(p+n+2) := by
  induction n with
  | zero => simp [visits]
  | succ n ih =>
    have hi := ih (Nat.le_of_succ_le h)
    rw [visits,Finset.sum_range_succ,paths h,← visits,add_right_comm,hi]
    rw [show p + n + 2 = p + (n+1) + 1 by omega,
      pow_succ (2:ℕ) (p+(n+1)+1)]
    ring

theorem visits_bound (p : ℕ) : visits p p ≤ 4 * 4^p := by
  have h := visits_exact (le_refl p)
  rw [← two_mul,pow_add (2:ℕ) (2*p) 2,pow_mul,show 2^(2:ℕ) = (4:ℕ) from rfl,mul_comm (4^p)] at h
  exact (Nat.le_add_right _ _).trans h.le

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
