/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vanishing of the polynomially bounded annihilator
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory


/-- A functional that grows at most polynomially on both
translated copies of one fixed bump. -/
def Tame (L : Packet →ₗ[ℂ] ℂ) :=
  ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : ℝ, 2 ≤ a →
    ‖L (probe a)‖ ≤ C*a^n ∧ ‖L (probe (-a))‖ ≤ C*a^n

/-- The leading scalar must vanish if a higher power is
bounded by a fixed lower power for all large positive inputs. -/
theorem force_zero {b K C : ℝ} (hb : 0 ≤ b) (hK : 0 < K)
    (h : ∀ a : ℝ, 2 ≤ a → b*(K*a^(n+1)) ≤ C*a^n) : b = 0 := by
  by_contra hne
  have hp := lt_of_le_of_ne hb (Ne.symm hne)
  let t := max 2 (C/(b*K)+1)
  have ht : 2 ≤ t := le_max_left _ _
  have hl : C/(b*K) < t := lt_of_lt_of_le (by linarith : C/(b*K) < C/(b*K)+1)
    (le_max_right _ _)
  have ht₀ : 0 < t := by linarith
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hl)
    (pow_pos ht₀ n)
  apply hh.not_ge
  rw [show t*(b*K)*t^n = b*(K*t^(n+1)) by rw [pow_succ]; ring]
  exact h t ht

/-- A polynomially bounded functional killing the shifted
range is zero on the whole compact test space. This argument
does not require a classification of general distributions. -/
theorem annihilator {L : Packet →ₗ[ℂ] ℂ} (hL : Tame L)
    (hz : ∀ f, L (shiftedOperator d f) = 0) : ∀ f, L f = 0 := by
  obtain ⟨n,C,_,h⟩ := hL
  obtain ⟨a,b,he⟩ := representation L hz
  obtain ⟨K,hK,hg⟩ := simultaneous_growth d (n+1)
  have ha : ‖a‖ = 0 := by
    refine force_zero (n := n) (C := C) (norm_nonneg _) hK fun x hx => ?_
    exact (mul_le_mul_of_nonneg_left (hg x hx).1 (norm_nonneg _)).trans
      (separate he (h x hx).1 (h x hx).2).1
  have hb : ‖b‖ = 0 := by
    refine force_zero (n := n) (C := C) (norm_nonneg _) hK fun x hx => ?_
    exact (mul_le_mul_of_nonneg_left (hg x hx).2 (norm_nonneg _)).trans
      (separate he (h x hx).1 (h x hx).2).2
  intro f
  rw [he,norm_eq_zero.mp ha,norm_eq_zero.mp hb,zero_mul,zero_mul,zero_add]

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
