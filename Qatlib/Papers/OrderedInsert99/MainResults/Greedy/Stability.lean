/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Distance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence in squared distance and the alternating fixed point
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

theorem exact_future (n t : ℕ) [NeZero n] (h : ExactStage n t (schedule n)) :
    ∀ u ≥ t, ExactStage n u (schedule n) :=
  fun u hu => (fixed_iff n u).mp (stays_one n t ((fixed_iff n t).mpr h) u hu)

theorem distance_probability (n t : ℕ) [NeZero n] :
    distance n t = 2 - 2 * sqrt (prob n t) := by
  have ht : 0 ≤ (sqrt n)⁻¹ * total n t :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)) (total_nonneg n t)
  have he : ((sqrt n)⁻¹ * total n t)^2 = prob n t := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), probability]
    ring
  rw [distance_formula, ← he, Real.sqrt_sq ht]

theorem finite (n t : ℕ) [NeZero n] :
    distance n t ≤ 2 * (1 - (n:ℝ)⁻¹)^(t+1) := by
  have hp : 0 ≤ prob n t := successProbability_nonneg _ _ _
  have he : prob n t ≤ sqrt (prob n t) := by
    nlinarith [unit_bound n t, Real.sq_sqrt hp, Real.sqrt_nonneg (prob n t)]
  rw [distance_probability]
  linarith only [he, failure n t]

/-- In norm the actual states approach the alternating target states,
even though the target parity itself changes at every step. -/
theorem convergence (n : ℕ) [NeZero n] : Tendsto (distance n) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul (limit n).sqrt)
  have he : distance n = (fun t => 2 - 2 * sqrt (prob n t)) :=
    funext (fun t => distance_probability n t)
  rw [he]
  simpa using h

theorem amplitude_error (n t : ℕ) [NeZero n] (p : Idx n) :
    ‖psi n (schedule n) t p - targetAmp n (t%2) p‖ ^ 2 ≤ 2 * (1 - (n:ℝ)⁻¹)^(t+1) :=
  le_trans (single_le_sum (f := fun q => ‖psi n (schedule n) t q - targetAmp n (t%2) q‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ p)) (finite n t)

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
