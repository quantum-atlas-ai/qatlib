/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.End
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlling parameter distance by the symmetric stiffness
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Algebraic formula for the scalar split time in the half-angle parameter. -/
theorem split_time : (2+rootAtSplit)*critical = 2 := by
  have he : critical = 2/(rootAtSplit+2) := by
    have hp := root_pos
    unfold critical ratioAtSplit
    field_simp
  rw [he,add_comm,mul_div_cancel₀ _ (by have := root_pos;positivity)]

/-- The symmetric stiffness dominates the distance from the critical
cotangent throughout the first phase. -/
theorem stiffness_lower (h : Single s z) : z-rootAtSplit ≤ stiffness z := by
  have hp := root_pos
  have ht := pow_le_pow_left₀ hp.le h.floor 4
  have hk := critical_stiffness
  unfold stiffness at *
  have hh : 1 ≤ 4*(z+rootAtSplit) := by linarith only [h.floor,root_bracket.1]
  linarith only [ht,hk,le_mul_of_one_le_left (sub_nonneg.mpr h.floor) hh]

/-- Exact equation relating the interpolation displacement to the stationary
cotangent and its stiffness. -/
theorem symmetric_time (h : Single s z) :
    (2+rootAtSplit)*2*z^3*(critical-s) =
      (1-s)*(4*z^2*(z-rootAtSplit)+rootAtSplit*stiffness z) := by
  have he := congrArg (fun t => (1-s)*t) h.equation
  have hs : (1-s)*(s/(1-s)) = s := mul_div_cancel₀ _ (sub_pos.mpr h.time.2).ne'
  unfold stiffness
  linarith only [congrArg (fun t => rootAtSplit*t) he,
    congrArg (fun t => rootAtSplit*z^3*t) hs,congrArg (fun t => z^3*t) split_time]

/-- Uniform parameter distance estimate in the first phase. -/
theorem before_distance (h : Single s z) : |s-critical| ≤ 100*stiffness z := by
  rw [abs_of_nonpos (sub_nonpos.mpr h.stop),neg_sub]
  have hz : 2/5 ≤ z := by linarith only [h.floor,root_bracket.1]
  have ht : 1/20 ≤ (2+rootAtSplit)*2*z^3 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/5) hz 3
    linarith only [he,mul_pos root_pos (pow_pos h.pos 3)]
  have hk : 4*z^2*(z-rootAtSplit)+rootAtSplit*stiffness z ≤ 5*stiffness z := by
    linarith only [stiffness_lower h,mul_le_of_le_one_left (sub_nonneg.mpr h.floor)
      (pow_le_one₀ h.pos.le h.top (n := 2)),mul_le_of_le_one_left h.stable critical_single.top]
  have hh := mul_le_mul_of_nonneg_left hk (sub_pos.mpr h.time.2).le
  linarith only [symmetric_time h,hh,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h.stop),
    mul_nonneg h.start h.stable]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
