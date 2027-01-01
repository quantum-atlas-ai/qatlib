/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalCosts

@[expose] public section

/-!
# The precision paid to each individual oracle word

With `κ = mν` collisions the clean-column tolerance is `ε/(8κ)`.
For a fixed model the resulting logarithmic budget differs from
`log(1/ε)` by at most a constant factor at small errors.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Concepts.QspSimulation.Achievability

variable {m n : ℕ} {ε : ℝ}

/-- The logarithm appearing in the degree at local accuracy. -/
def localLog (m n : ℕ) (ε : ℝ) := jaLogBudget (target (tolerance m n ε / 2))

theorem local_log (hm : 0 < m) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    localLog m n ε = Real.log (13824000 * ((m : ℝ) * n)^2 / ε^2) := by
  let η := tolerance m n ε / 2
  have hη : 0 < η := half_pos (tolerance_pos hm hn he)
  have hκ : 1 ≤ ((m*n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hn
  have hs : η ≤ 1 := by
    unfold η tolerance
    rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    linarith
  have hk : η^2 / 6750 ≤ 1 := by linarith [pow_le_one₀ hη.le hs (n := 2)]
  change Real.log (32 / min (min 1 (η^2/6750)) 1) = _
  rw [min_eq_right hk,min_eq_left hk]
  congr 1
  unfold η tolerance
  rw [Nat.cast_mul]
  field_simp
  ring

theorem log_bounds (hm : 0 < m) (hn : 0 < n) (he : 0 < ε)
    (hL : 1 < Real.log (1/ε))
    (hk : 13824000 * ((m : ℝ) * n)^2 * ε^3 ≤ 1) :
    Real.log (1/ε) ≤ localLog m n ε ∧ localLog m n ε ≤ 5 * Real.log (1/ε) := by
  have he' : ε ≤ 1 := by
    have h : (1 : ℝ) < 1 / ε := (Real.log_pos_iff (by positivity)).mp (by linarith)
    exact le_of_lt ((one_lt_div he).mp h)
  rw [local_log hm hn he he']
  constructor
  · apply Real.log_le_log (by positivity)
    have hκ : (1 : ℝ) ≤ m * (n : ℝ) := by exact_mod_cast Nat.mul_pos hm hn
    field_simp
    linarith only [he',one_le_pow₀ hκ (n := 2)]
  · rw [show 5 * Real.log (1/ε) = Real.log ((1/ε)^5) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    field_simp
    linarith only [hk]

theorem log_factor_ge_one (hL : 1 < Real.log (1/ε)) : 1 ≤ qsvtLogFactor ε := by
  rw [qsvtLogFactor,le_div_iff₀ (Real.log_pos hL),one_mul]
  linarith only [Real.log_le_sub_one_of_pos (show 0 < Real.log (1/ε) by linarith)]

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
