/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.LaurentDefs
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Recovery of all Laurent coefficients from the two twisted grids
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

variable {n : ℕ}

/-- A Laurent window vanishing on both grids has only zero coefficients.
Outside the printed window no value of the coefficient function is tested. -/
theorem zero_window (q : ℤ → ℂ)
    (hq : ∀ z : ℂ, ‖z‖ = 1 → paperLaurent n q z = 0)
    (j : ℤ) (hj : j.natAbs < n) : q j = 0 := by
  have hn : 0 < n := by omega
  have h (t : ℕ) (i : Fin n) :
      (if i.val = 0 then q 0 else q (i.val : ℤ) + (-1 : ℂ)^t * q ((i.val : ℤ)-n)) = 0 := by
    apply coeff_zero_of_twisted_root_evaluations hn t
      (fun a => if a.val = 0 then q 0 else q (a.val : ℤ) + (-1 : ℂ)^t * q ((a.val : ℤ)-n)) _ i
    intro z hz
    rw [← sum_laurent_window_at_root hn t q z hz]
    exact hq z (norm_eq_one_of_twisted_root hn t hz)
  by_cases hz : j = 0
  · simpa [hz] using h 0 ⟨0,hn⟩
  let i : Fin n := ⟨if 0 < j then j.toNat else (j+n).toNat,by split <;> omega⟩
  have hi : i.val ≠ 0 := by unfold i; dsimp; split <;> omega
  have h₀ := h 0 i
  have h₁ := h 1 i
  simp only [hi, ite_false, pow_zero, one_mul, pow_one, neg_one_mul] at h₀ h₁
  by_cases hp : 0 < j
  · have hi' : (i.val : ℤ) = j := by simp [i,hp,Int.toNat_of_nonneg hp.le]
    rw [← hi']
    linear_combination h₀ / 2 + h₁ / 2
  · have hi' : (i.val : ℤ) - n = j := by simp [i,hp]; omega
    rw [← hi']
    linear_combination h₀ / 2 - h₁ / 2

/-- Agreement on the circle identifies a completely unrestricted pair of
coefficient arrays throughout the printed range of offsets. -/
theorem identify (q r : ℤ → ℂ)
    (he : ∀ z : ℂ, ‖z‖ = 1 → paperLaurent n q z = paperLaurent n r z)
    (j : ℤ) (hj : j.natAbs < n) : q j = r j := by
  refine sub_eq_zero.mp (zero_window (n := n) (fun k => q k - r k) ?_ j hj)
  intro z hz
  simp only [sub_mul, Finset.sum_sub_distrib, paperLaurent]
  exact sub_eq_zero.mpr (he z hz)

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
