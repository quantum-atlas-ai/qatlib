/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalLog

@[expose] public section

/-!
# From the local precision to a global logarithmic factor

The comparison charges all fixed matrix gates as well as both directions
of the controlled PREPARE and SELECT operations.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Concepts.QspSimulation.Achievability

variable {m n : ℕ} {ε : ℝ}

private theorem denominator {L J B : ℝ} (hL : 1 < L) (hB : 0 < B) (hs : B^2 ≤ L)
    (h₁ : L ≤ J) (h₂ : J ≤ 5*L) :
    J / Real.log (1 + J / B) ≤ 10 * (L / Real.log L) := by
  have hp : 0 < L := by linarith
  have hd : Real.log L / 2 ≤ Real.log (1 + J / B) := by
    rw [← Real.log_sqrt hp.le]
    refine Real.log_le_log (Real.sqrt_pos.mpr hp) ?_
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [le_div_iff₀ hB]
    have h : B ≤ Real.sqrt L := (Real.le_sqrt hB.le hp.le).mpr hs
    exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
      ((Real.mul_self_sqrt hp.le).le.trans h₁)
  have hl := Real.log_pos hL
  refine (div_le_div₀ (by positivity) h₂ (by positivity) hd).trans ?_
  exact le_of_eq (by ring)

theorem scaled_degree (hm : 0 < m) (hn : 0 < n) (he : 0 < ε)
    (hL : 1 < Real.log (1/ε)) (hk : 13824000 * ((m : ℝ) * n)^2 * ε^3 ≤ 1)
    {s : ℝ} (hs : (max (2*|s|) 1)^2 ≤ Real.log (1/ε)) :
    (degree s (tolerance m n ε / 2) : ℝ) ≤
      11 * (2 * |s| + 1 + 10 * qsvtLogFactor ε) := by
  obtain ⟨ha,hb⟩ := log_bounds hm hn he hL hk
  have h := denominator hL (by positivity) hs ha hb
  refine (degree_bounds s (half_pos (tolerance_pos hm hn he))).2.2.2.2.trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right h _) (by norm_num)

/-- This bound covers the whole instruction list, including the preparations
inserted during SELECT expansion. -/
theorem word_bound (hm : 0 < m) (hn : 0 < n) (he : 0 < ε)
    (hL : 1 < Real.log (1/ε)) (hk : 13824000 * ((m : ℝ) * n)^2 * ε^3 ≤ 1)
    {α τ : ℝ} (ha : 0 ≤ α) (ht : 0 ≤ τ) (hs : (max (2*|α*τ|) 1)^2 ≤ Real.log (1/ε)) :
    let η := tolerance m n ε / 2
    ((queries α τ η + gates α τ η : ℕ) : ℝ) ≤ 53000 * (α * τ + qsvtLogFactor ε) := by
  intro η
  have hu := log_factor_ge_one hL
  have hv := mul_nonneg ha ht
  by_cases hz : α = 0
  · simp only [queries,gates,hz,ite_true,zero_add,Nat.cast_zero,zero_mul]
    linarith
  have h := scaled_degree hm hn he hL hk hs
  rw [abs_of_nonneg hv] at h
  rw [queries,gates,ite_eq_right hz,ite_eq_right hz,calls]
  unfold η
  push_cast
  linarith only [h,hu,hv]

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
