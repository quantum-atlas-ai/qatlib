/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Program
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The quadratic-depth work bound for the streamed program

For each pass m the exact number of visits is twice 2^(p+m).
The constants below refer to the scalar cell model in Loops. No
precomputed exponential-size table is used.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

theorem pass_bound {t : ℕ} (h : t ≤ p) :
    (histories p t).card * cells p t ≤ 10 * 2^(p+t) * (p+(t+1)^2) := by
  rw [paths h,pow_succ]
  refine (Nat.mul_le_mul_left _ (cells_bound p t)).trans ?_
  exact le_of_eq (by ring)

theorem cost_bound (hp : 0 < p) : cost p p ≤ 100 * p^2 * 4^p := by
  have hu (u : ℕ) (h : u < p) : cells p (u+1) ≤ 25 * p^2 := by
    have hl : (u+1+1)^2 ≤ (p+1)^2 := Nat.pow_le_pow_left (by omega) _
    apply (cells_bound p (u+1)).trans
    nlinarith [Nat.mul_le_mul_left p hp]
  calc
    cost p p ≤ ∑ u ∈ Finset.range p, (histories p (u+1)).card * (25*p^2) :=
      Finset.sum_le_sum fun u h => Nat.mul_le_mul_left _ (hu u (Finset.mem_range.mp h))
    _ = visits p p * (25*p^2) := by rw [visits,Finset.sum_mul]
    _ ≤ 4 * 4^p * (25*p^2) := Nat.mul_le_mul_right _ (visits_bound p)
    _ = _ := by ring

theorem size_le (p : ℕ) : p ≤ 4^p :=
  (Nat.lt_two_pow_self (n := p)).le.trans (Nat.pow_le_pow_left (by decide) p)

/-- Actual returned observable and work counter in the same run. -/
theorem bound (β γ : Fin p → ℝ) (hp : 0 < p) :
    (program β γ hp).1 = nuPInf β γ ∧ (program β γ hp).2 ≤ 103 * p^2 * 4^p := by
  rw [program_spec]
  refine ⟨rfl,?_⟩
  have hl : p*(p*p) ≤ p^2 * 4^p := by
    rw [mul_comm p (p*p),pow_two]
    exact Nat.mul_le_mul_left _ (size_le p)
  have he : p+1 ≤ 2 * (p^2 * 4^p) := by
    have h₂ : p ≤ p^2 := by nlinarith
    have h₃ : p^2 ≤ p^2 * 4^p := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  change cost p p + p*(p*p) + (p+1) ≤ _
  linarith only [cost_bound hp,hl,he]

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
