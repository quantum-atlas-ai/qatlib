/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Comparing edge counts and padded-list search costs

The list estimate in Theorem 1 of [AmbainisSpalek2006] is expressed in terms
of the numbers of vertices and edges. For the sizes below, that estimate is
asymptotically smaller than a cost proportional to the number of rows times
the square root of their length.
-/

set_option autoImplicit false
open Filter Asymptotics

namespace Qatlib.Papers.QMatchingFlow05.LayerBfs

/-- The edge-count expression of Theorem 1 is little-o of the row search scale
on graphs with `2k+3` vertices, `5k+4` edges, and `k` unknown slots per row. -/
theorem sparse_list_estimate_is_little_o :
    (fun k : ℕ => Real.sqrt ((2*(k:ℝ)+3)*(5*(k:ℝ)+4)) * Real.log (2*(k:ℝ)+3))
      =o[atTop] (fun k : ℕ => (k:ℝ) * Real.sqrt (k:ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have hlog := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.def (show 0 < c / 14 by positivity), eventually_ge_atTop 3] with k h hk
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hm : (0:ℝ) ≤ 5*(k:ℝ)+4 := by positivity
  have hs : Real.sqrt ((2*(k:ℝ)+3)*(5*(k:ℝ)+4)) ≤ 7*(k:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      (2*(k:ℝ)+3)*(5*(k:ℝ)+4) ≤ (5*(k:ℝ))*(9*(k:ℝ)) :=
        mul_le_mul (by linarith) (by linarith) hm (by positivity)
      _ ≤ (7*(k:ℝ))^2 := by nlinarith [sq_nonneg (k:ℝ)]
  have hl : Real.log (2*(k:ℝ)+3) ≤ 2*Real.log (k:ℝ) := by
    calc
      Real.log (2*(k:ℝ)+3) ≤ Real.log ((k:ℝ)^2) :=
        Real.log_le_log (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr hk') (by positivity : (0:ℝ) ≤ k+1)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hklog : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by linarith)
  have hnlog : 0 ≤ Real.log (2*(k:ℝ)+3) := Real.log_nonneg (by linarith)
  change ‖Real.log (k:ℝ)‖ ≤ c / 14 * ‖(k:ℝ)^((1:ℝ)/2)‖ at h
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hklog, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hnlog),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
  calc
    _ ≤ (7*(k:ℝ))*(2*(c/14 * Real.sqrt (k:ℝ))) :=
      mul_le_mul hs (hl.trans (by linarith)) hnlog (by positivity)
    _ = _ := by ring

/-- Any cost bounded below by a positive multiple of the row search scale on
this family exceeds every constant multiple of the edge-count estimate. -/
theorem row_search_cost_not_is_big_o {T : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (hT : ∀ᶠ k : ℕ in atTop, a * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ (T k : ℝ)) :
    ¬ (fun k : ℕ => (T k : ℝ)) =O[atTop]
      (fun k : ℕ => Real.sqrt ((2*(k:ℝ)+3)*(5*(k:ℝ)+4)) * Real.log (2*(k:ℝ)+3)) := by
  intro h
  have small := h.trans_isLittleO sparse_list_estimate_is_little_o
  obtain ⟨k, h₁, h₂, hk⟩ := (hT.and ((small.def (show 0 < a / 2 by positivity)).and
    (eventually_ge_atTop 1))).exists
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hscale : 0 < (k:ℝ) * Real.sqrt (k:ℝ) := by positivity
  change ‖(T k : ℝ)‖ ≤ a / 2 * ‖(k:ℝ) * Real.sqrt (k:ℝ)‖ at h₂
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hscale.le] at h₂
  nlinarith [mul_pos ha hscale]

end Qatlib.Papers.QMatchingFlow05.LayerBfs
