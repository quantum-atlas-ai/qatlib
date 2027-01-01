/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Threshold
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A near eigenstate at the first rate of a different configuration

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

/-- Coefficient of the active-row mode outside the first resonance. -/
def response (k : ℕ) (β : ℝ) := (k:ℝ) / (β-firstCenter k)

/-- Combining the two approximate modes cancels the large row term. -/
theorem cancel_row (hb : 1 < β) (hne : β ≠ firstCenter k) :
    response k β * (1-k*markedWeight β) = k * markedWeight β := by
  rw [detuning_out hb,response,← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]

/-- Corrected initial state at an off-resonant rate. -/
def trapped (R : Finset (Label m)) (F : Finset (Vertex m)) (k : ℕ) (β : ℝ) :=
  (ρ m:ℂ)^2 • (incoming F β + (response k β:ℂ) • outgoing R F β)

/-- Remainder after the cancellation of the row term. -/
def trapDefect (R : Finset (Label m)) (F : Finset (Vertex m)) (k : ℕ) (β : ℝ) :=
  (markedWeight β:ℂ) • (indicator F - indicator (reverseSet F)) +
  (response k β:ℂ) • ((ρ m:ℂ)^2 •
    (indicator (back R) - op (adjacency m) (correction R F β) - (R.card:ℂ) • whole m))

/-- Exact shifted equation on all M(M+1) coordinates. -/
theorem Layout.trap_eq (h : Layout R F k) (hm : 0 < m) (hb : 1 < β)
    (hne : β ≠ firstCenter k) (he : (m:ℝ)*γ = β) :
    shifted F γ (trapped R F k β) =
      ((ρ m:ℂ)^4*β) • trapDefect R F k β := by
  have ht : (response k β:ℂ) * (1-k*(markedWeight β:ℂ)) = k * (markedWeight β:ℂ) := by
    exact_mod_cast cancel_row hb hne
  rw [trapped,map_smul,map_add,h.incoming_eq hb he,map_smul,h.outgoing_eq hm hb he,
    smul_add (response k β:ℂ),← mul_smul (response k β:ℂ),mul_left_comm (response k β:ℂ),
    ht,trapDefect,rate_eq hm he]
  module

/-- Constant multiplying M^(-2) in the shifted residual. -/
def trapCap (p k : ℕ) (β : ℝ) :=
  2*(2*Real.sqrt ((p:ℝ)*k)) +
  |response k β| * (Real.sqrt p + 3*correctionCap p k + p*2)

/-- The unscaled error is bounded uniformly in the size and bridge pattern. -/
theorem Layout.trap_bound (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    ‖trapDefect R F k β‖ ≤ trapCap R.card k β := by
  rw [trapDefect,trapCap]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [real_norm]
    exact mul_le_mul hb.weight h.mark_difference (norm_nonneg _) (by norm_num)
  rw [real_norm,rho2_norm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (sq_nonneg _)).trans ?_) (abs_nonneg _)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [sq,mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (rho_pos hm).le (norm_nonneg _))
      (rho_le hm)).trans (h.free_bound hm hb)
  · rw [norm_smul,Complex.norm_natCast,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (scaled_whole_bound hm) (by positivity)

end Qatlib.Papers.WongMultimark16.Search.Physical
