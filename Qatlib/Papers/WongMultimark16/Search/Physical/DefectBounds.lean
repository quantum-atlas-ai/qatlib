/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FirstDefect
public import Qatlib.Papers.WongMultimark16.Search.Physical.ModeBounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite first-stage defects at the physical scales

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

/-- The center is positive for all nonnegative counts. -/
theorem firstCenter_pos (k : ℕ) : 0 < firstCenter k := by
  unfold firstCenter
  positivity

/-- Bound on the first defect after paying the extra power of ρ. -/
def inCost (m p k : ℕ) (β : ℝ) :=
  |β-firstCenter k| * 2*Real.sqrt p +
  ρ m * (((k:ℝ)+2)*2*(2*Real.sqrt ((p:ℝ)*k))) +
  ρ m * (firstCenter k * rowCap p k)

/-- The part of the reverse defect independent of the leading row term. -/
def remainderCost (m p k : ℕ) (β : ℝ) :=
  ρ m * (((k:ℝ)+2)*(Real.sqrt p+3*correctionCap p k)) +
  |β-firstCenter k| * p*2 + (ρ m)^2 * (firstCenter k*p*2*Real.sqrt ((p:ℝ)*k))

/-- The first equation only depends on ordinary detuning and powers of ρ. -/
theorem Layout.in_bound (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    ρ m * ‖inDefect R F k β‖ ≤ inCost m R.card k β := by
  have hr := (rho_pos hm).le
  rw [inDefect,inCost]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) hr).trans ?_
  rw [mul_add,mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [real_norm,abs_mul,mul_left_comm,scaled_rows hm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.weight
      (abs_nonneg _)) (Real.sqrt_nonneg _)
  · rw [real_norm,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul hb.bound hb.weight (abs_nonneg _) (by positivity))
      h.mark_difference (norm_nonneg _) (by positivity)) hr
  · rw [real_norm,abs_of_pos (firstCenter_pos k)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.row_change hm hb) (firstCenter_pos k).le) hr

/-- All terms left after extracting the active-row detuning vanish at resonance. -/
theorem Layout.remainder_bound (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    ‖remainder R F k β‖ ≤ remainderCost m R.card k β := by
  rw [remainder,remainderCost,rho2_norm]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) (sq_nonneg _)).trans ?_
  rw [mul_add,mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [real_norm,sq,mul_assoc,mul_left_comm (ρ m) |β|]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hb.bound (h.free_bound hm hb)
        (mul_nonneg (rho_pos hm).le (norm_nonneg _)) (by positivity)) (rho_pos hm).le
  · rw [real_norm,abs_mul,abs_sub_comm,abs_of_nonneg (show 0 ≤ (R.card:ℝ) by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (scaled_whole_bound hm) (by positivity)
  · rw [real_norm,abs_mul,abs_mul,abs_of_pos (firstCenter_pos _),
      abs_of_nonneg (show 0 ≤ (R.card:ℝ) by positivity),h.size.1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb.weight (mul_nonneg (firstCenter_pos _).le (by positivity)))
      (Real.sqrt_nonneg _)) (sq_nonneg _)

end Qatlib.Papers.WongMultimark16.Search.Physical
