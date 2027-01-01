/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success one is equivalent to the exact greedy target state
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)
open Momentum

variable {n k j : ℕ}


open Filter Topology

/-- Squared distance to the target with the parity of the stopping time. -/
def distance (n t : ℕ) :=
  ∑ p, ‖psi n (schedule n) t p - targetAmp n (t%2) p‖ ^ 2

theorem distance_nonneg (n t : ℕ) : 0 ≤ distance n t := sum_nonneg fun _ _ => sq_nonneg _

theorem distance_zero (n t : ℕ) :
    distance n t = 0 ↔ ExactStage n t (schedule n) := by
  constructor
  · intro h p
    have hp := single_le_sum
      (f := fun q => ‖psi n (schedule n) t q - targetAmp n (t%2) q‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ p)
    rw [distance] at h
    rw [h] at hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  · intro h
    exact sum_eq_zero fun p _ => by rw [h p, sub_self, norm_zero]; norm_num

variable [NeZero n]

theorem distance_formula (n t : ℕ) [NeZero n] :
    distance n t = 2 - 2 * ((sqrt n)⁻¹ * total n t) := by
  have hs : distance n t = ∑ p ∈ modes n t, (value n t p - (sqrt n)⁻¹)^2 := by
    rw [distance, evolves, modes, sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : p.val%2 = t%2
    · rw [targetAmp, ite_eq_left h, wave, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, ite_eq_left h]
    · simp [targetAmp, h, active n t p h]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have hm : (n:ℝ) * ((sqrt n)⁻¹)^2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ hn]
  rw [hs]
  simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  rw [active_energy, active_sum, sum_const, count, nsmul_eq_mul, hm]
  ring

theorem fixed_iff (n t : ℕ) [NeZero n] : prob n t = 1 ↔ ExactStage n t (schedule n) := by
  constructor
  · intro h
    rw [← distance_zero, distance_formula]
    have he : ((sqrt n)⁻¹ * total n t)^2 = 1 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm, ← div_eq_mul_inv]
      exact (probability n t).symm.trans h
    nlinarith only [he, mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)) (total_nonneg n t)]
  · exact exactStage_prob n t (NeZero.pos n) _

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
