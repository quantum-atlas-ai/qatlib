/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.PairedMoment

@[expose] public section

/-!
# Symmetries of all eight triangular regions

The summands above the later layer cancel in pairs before the last
spin is read. On the remaining strings that spin matches its partner.
The argument also gives the precise summation cutoff for placement.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


theorem zz_star (x y : Bool) : star (zz x y) = zz x y := by
  simp [zz]

variable (β γ : Fin p → ℝ) (m : ℕ)

/-- Reflection through the middle conjugates the moment. -/
theorem reflected {j k j' k' : Pos p}
    (hj : ∀ a : Bits p, rev a j = a j') (hk : ∀ a : Bits p, rev a k = a k') :
    G β γ m j k = star (G β γ m j' k') := by
  rw [G_moment,moment,← (reverseEquiv p).sum_comp,moment,star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [reverseEquiv,Equiv.coe_fn_mk,hj,hk,weight_reverse,star_mul',zz_star]

/-- Eq. (A.25) for the middle row. -/
theorem G_center (r : Fin p) :
    G β γ m (middle p) (left r) = star (G β γ m (middle p) (right r)) :=
  reflected β γ m reverse_middle (fun a => reverse_left a r)

/-- At column s the sum only needs levels strictly below the
one-based column number. -/
theorem G_restrict {r s : Fin p} (hrs : r < s) {j : Pos p} (hj : j = left s ∨ j = right s) :
    G β γ m (left r) j =
      ∑ a with T a ≤ s.val, weight β γ m a * zz (a (left r)) (a j) := by
  rw [G_moment,moment]
  simp only [weight,mul_assoc]
  apply truncate
  intro a ha
  have hr : r.val < T a := lt_trans hrs ha
  rcases hj with rfl | rfl <;>
    simp only [H_prime,prime_left,prime_right,ite_eq_left ha,ite_eq_left hr,zz_both]

/-- Eqs. (A.26)–(A.28): either sign of the later index gives the same value. -/
theorem G_later {r s : Fin p} (hrs : r < s) :
    G β γ m (left r) (left s) = G β γ m (left r) (right s) := by
  rw [G_restrict β γ m hrs (Or.inl rfl),G_restrict β γ m hrs (Or.inr rfl)]
  exact Finset.sum_congr rfl fun a ha => by rw [matched a (Finset.mem_filter.mp ha).2]

/-- Property (4) of Section 3.2, with the sign of each index explicit. -/
theorem triangular {r s : Fin p} (hrs : r < s) :
    G β γ m (left r) (left s) = G β γ m (left r) (right s) ∧
    G β γ m (left r) (left s) = star (G β γ m (right r) (right s)) ∧
    G β γ m (left r) (left s) = star (G β γ m (right r) (left s)) := by
  refine ⟨G_later β γ m hrs,reflected β γ m (fun a => reverse_left a r)
    (fun a => reverse_left a s),?_⟩
  exact (G_later β γ m hrs).trans
    (reflected β γ m (fun a => reverse_left a r) (fun a => reverse_right a s))

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
