/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FirstFrequency
public import Qatlib.Papers.WongMultimark16.Search.Physical.FullBounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Norm estimates from the actual sizes of the vertex sets

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- The total counting state scaled to amplitude 1/M. -/
theorem scaled_whole (m : ℕ) : (ρ m:ℂ)^2 • whole m = flat m := by
  ext1 v
  simp [whole,flat_at,ind_at]

/-- A convenient bound in units of M. -/
theorem scaled_whole_bound (hm : 0 < m) : (ρ m)^2 * ‖whole m‖ ≤ 2 := by
  rw [← rho2_norm,scaled_whole]
  exact flat_le hm

/-- One square-root normalization leaves the square root of the number of rows. -/
theorem scaled_rows (hm : 0 < m) (R : Finset (Label m)) :
    ρ m * ‖indicator (rows R)‖ = Real.sqrt R.card := by
  rw [ind_norm,rows_card,Nat.cast_mul,Real.sqrt_mul (by positivity),mul_left_comm,
    mul_comm (ρ m),sqrt_rho hm,mul_one]

/-- Identical norm formula on the reverse columns. -/
theorem scaled_back (hm : 0 < m) (R : Finset (Label m)) :
    ρ m * ‖indicator (back R)‖ = Real.sqrt R.card := by
  rw [ind_norm,back_card]
  simpa only [ind_norm,rows_card] using scaled_rows hm R

/-- Precise marked count for the direct indicator and its reverse. -/
theorem Layout.size (h : Layout R F k) :
    ‖indicator F‖ = Real.sqrt ((R.card:ℝ)*k) ∧
    ‖indicator (reverseSet F)‖ = Real.sqrt ((R.card:ℝ)*k) := by
  simp [ind_norm,reverse_card,h.count]

/-- The two bridge orientations are at most twice the marked norm apart. -/
theorem Layout.mark_difference (h : Layout R F k) :
    ‖indicator F - indicator (reverseSet F)‖ ≤ 2*Real.sqrt ((R.card:ℝ)*k) := by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [h.size.1,h.size.2,two_mul]

/-- Uniform bound on the size of the marked part of both first-stage modes. -/
theorem Layout.weighted_size (h : Layout R F k) (hb : Near k β) :
    ‖(markedWeight β:ℂ) • indicator F‖ ≤ 2*Real.sqrt ((R.card:ℝ)*k) := by
  rw [real_norm,h.size.1]
  exact mul_le_mul_of_nonneg_right hb.weight (Real.sqrt_nonneg _)

/-- Adjacency of the localized correction is small enough after one
normalization to give a uniform error estimate. -/
theorem Layout.free_bound (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    ρ m * ‖indicator (back R) - op (adjacency m) (correction R F β)‖ ≤
      Real.sqrt R.card + 3*correctionCap R.card k := by
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add le_rfl (h.correction_bound hm hb).2)) (rho_pos hm).le).trans_eq ?_
  rw [mul_add,scaled_back hm]
  linear_combination 3 * correctionCap R.card k * sqrt_rho hm

end Qatlib.Papers.WongMultimark16.Search.Physical
