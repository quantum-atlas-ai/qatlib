/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.TransitionRates
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The planar transition and the all-time bound above it

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


open Real

/-- The logarithm of the number of vertices in a square of side n. -/
def planarLog (n : ℕ) := Real.log ((n:ℝ)^2)

/-- Leading coefficient of the two-dimensional finite first moment. -/
def planarRate : ℝ := (4*Real.pi)⁻¹

/-- The bounded additive remainder is negligible on any logarithmically
detuned family. -/
theorem planar_center {a : ℝ} (ha : 0 < a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      0 < planarLog n ∧ |latSum1 n 2 - planarRate * planarLog n| ≤ a * planarLog n / 16 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (8 * marginalBudget 2 1 / a))
  refine ⟨max 48 m,?_⟩
  intro n hn inst
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hu := hm.trans_le (Nat.cast_le.mpr (show m ≤ n by omega))
  have hl := (div_lt_iff₀ ha).mp
    ((Real.lt_log_iff_exp_lt (by linarith : 0 < (n:ℝ))).mpr hu)
  have he : planarLog n = 2 * Real.log n := by rw [planarLog,Real.log_pow,Nat.cast_ofNat]
  refine ⟨by rw [he];linarith [Real.log_pos h1],?_⟩
  refine le_trans ?_ (show marginalBudget 2 1 ≤ a * planarLog n / 16 by rw [he];linarith)
  rw [planarRate,planarLog,← div_eq_inv_mul]
  exact planar_first_log (by omega)

/-- The sided losses in (53) and (59) are O(1/log² N) at fixed relative
logarithmic offsets. Both states refer to the full marked Hamiltonian. -/
theorem planar_transition {a : ℝ} (ha : 0 < a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ : ℝ, 0 < γ →
      let Δ := 15 * a * planarLog n / 16
      ((planarRate + a) * planarLog n ≤ γ →
        concentration true n 2 γ Δ (217/256 * (n:ℝ)^2)) ∧
      (γ ≤ (planarRate - a) * planarLog n →
        concentration false n 2 γ Δ (4 * (217/256 * (n:ℝ)^2))) := by
  obtain ⟨m,hm⟩ := planar_center ha
  refine ⟨max 2 m,?_⟩
  intro n hn inst γ hg
  obtain ⟨hl,hh⟩ := hm n (by omega)
  obtain ⟨h1,h2⟩ := abs_le.mp hh
  dsimp only
  constructor
  · intro hc
    exact (ground_transition hg (by positivity) (by linarith)).mono (second_square_bound n)
  · intro hc
    exact (excited_transition (by omega) (by decide) hg (by positivity) (by linarith)).mono
      (mul_le_mul_of_nonneg_left (second_square_bound n) (by norm_num))

/-- Uniform success bound of order 1/N on the high-coupling side in (65).
The coefficient is independent of n, time and the marked site. -/
theorem planar_above {a : ℝ} (ha : 0 < a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ : ℝ, (planarRate + a) * planarLog n ≤ γ →
      ∀ (w : V n 2) (t : ℝ),
        (n:ℝ)^2 * success γ w t ≤ (32 * (planarRate + a) / (15*a))^2 := by
  obtain ⟨m,hm⟩ := planar_center ha
  refine ⟨m,?_⟩
  intro n hn inst γ hg w t
  obtain ⟨hl,hh⟩ := hm n hn
  have hp : 0 < planarRate := by unfold planarRate;positivity
  have he : latSum1 n 2 ≤ (planarRate + a/16) * planarLog n := by linarith [(abs_le.mp hh).2]
  have hc : latSum1 n 2 < γ := by nlinarith
  have h := above_critical γ w hc t
  have hb : 2 * (γ / (γ - latSum1 n 2)) ≤ 32 * (planarRate + a) / (15*a) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (sub_pos.mpr hc) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 32 * (planarRate+a) by positivity),
      mul_le_mul_of_nonneg_left hg (show 0 ≤ 32 * planarRate + 2*a by positivity)]
  have hv := pow_le_pow_left₀ (by positivity) (h.trans hb) 2
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm] at hv
  exact hv

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
