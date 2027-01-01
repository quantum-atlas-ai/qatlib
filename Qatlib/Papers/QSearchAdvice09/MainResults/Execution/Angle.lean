/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Amplify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An exact search angle at the cost of Theorem 1.1

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

/-- Grover iterations for a block containing m possible positions. -/
def rotations (m : ℕ) := ⌈Real.pi / 4 * Real.sqrt m⌉₊

/-- A diluted amplitude chosen so the final angle is exactly π/2. -/
def angle (m : ℕ) : ℝ := Real.pi / (4*(rotations m:ℝ)+2)

/-- Equal amplitudes on the active positions, with leftover mass in
one unmarked response coordinate. -/
def amplitude (m : ℕ) := Real.sin (angle m)

/-- Angle and sign conditions including the empty block. -/
theorem angle_range (m : ℕ) :
    0 ≤ angle m ∧ angle m ≤ Real.pi/2 ∧ 0 ≤ amplitude m := by
  have h₀ : 0 < angle m := by unfold angle; positivity
  have h₁ : angle m ≤ Real.pi/2 := div_le_div_of_nonneg_left
    Real.pi_pos.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (rotations m)])
  exact ⟨h₀.le,h₁,Real.sin_nonneg_of_nonneg_of_le_pi h₀.le (by linarith [Real.pi_pos])⟩

/-- The chosen success amplitudes fit into a unit column. -/
theorem fits (m : ℕ) : (m:ℝ)*amplitude m^2 ≤ 1 := by
  obtain ⟨h,_,hs⟩ := angle_range m
  have hb : Real.sqrt m * angle m ≤ 1 := by
    rw [angle,← mul_div_assoc]
    apply (div_le_one (by positivity)).mpr
    have hq : Real.pi / 4 * Real.sqrt m ≤ (rotations m:ℝ) := Nat.le_ceil _
    linarith only [hq]
  have ha : Real.sqrt m * amplitude m ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sin_le h) (Real.sqrt_nonneg _)).trans hb
  have hh := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hs) ha 2
  rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg m),one_pow] at hh

/-- Any active mark in the block is read with certainty at the
specified depth. -/
theorem exact_angle (m : ℕ) :
    amplSuccessProb (Real.arcsin (Real.sqrt (amplitude m^2))) (rotations m) = 1 := by
  obtain ⟨h₀,h₁,h₂⟩ := angle_range m
  have h : (2*(rotations m:ℝ)+1)*angle m = Real.pi/2 := by
    unfold angle
    field_simp
    ring
  rw [amplSuccessProb,Real.sqrt_sq h₂,amplitude,Real.arcsin_sin (by linarith [Real.pi_pos]) h₁,
    h,Real.sin_pi_div_two,one_pow]

/-- Each completed block has at most this query cost, verification included. -/
theorem rotation_price (m : ℕ) :
    (rotations m:ℝ)+1 ≤ 2+(Real.pi/4)*Real.sqrt m := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ Real.pi/4*Real.sqrt m by positivity)
  unfold rotations
  linarith

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
