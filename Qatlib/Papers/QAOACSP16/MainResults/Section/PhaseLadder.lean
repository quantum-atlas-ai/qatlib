/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.DegreeAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sequence of actual degrees whose shared phase approaches a sine minimum

A square degree lets the square root follow a rounded multiple of
2π. The error in the phase stays below one quarter of a radian.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Collision

open Estimate

/-- A phase at which the sine is exactly minus one. -/
def trough (n : ℕ) := -Real.pi/2 + (↑(n+1) : ℝ)*(2*Real.pi)

/-- Uniform quadratic upper bound valid at any phase offset. -/
theorem near (n : ℕ) (x : ℝ) :
    Real.sin (trough n + x) ≤ -1 + x^2/2 := by
  rw [trough,show -Real.pi/2 + (↑(n+1) : ℝ)*(2*Real.pi) + x =
    x-Real.pi/2+(↑(n+1) : ℝ)*(2*Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi,Real.sin_sub_pi_div_two]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := x)]

/-- Arbitrarily large degrees with square root close to the desired phase. -/
theorem ladder (n : ℕ) :
    ∃ D : ℕ, n ≤ D ∧ 0 < D ∧ phaseAngle D ≤ 1/4 ∧
      0 ≤ Real.sqrt D / 4 - trough n ∧ Real.sqrt D / 4 - trough n ≤ 1/4 := by
  let a := ⌈4*trough n⌉₊
  have ht : (n:ℝ)+4 ≤ 4*trough n := by
    unfold trough
    push_cast
    nlinarith [Real.two_le_pi,Nat.cast_nonneg (α := ℝ) n]
  have ha : 4*trough n ≤ a := Nat.le_ceil _
  have hu : (a:ℝ) < 4*trough n + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn : n+4 ≤ a := by exact_mod_cast ht.trans ha
  have hp : 0 < a := by omega
  have hs : Real.sqrt (↑(a^2) : ℝ) = a := by
    rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
  refine ⟨a^2,le_trans (by omega : n ≤ a) (Nat.le_self_pow (by decide) a),
    pow_pos hp _,?_,?_,?_⟩
  · rw [phaseAngle,hs,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [ht,ha,Nat.cast_nonneg (α := ℝ) n]
  · rw [hs]
    linarith only [ha]
  · rw [hs]
    linarith only [hu]

/-- Sine at the actual shared-block phase. The imbalance term
has a finite second moment D under the sign law. -/
theorem shared_phase {n D : ℕ} (hD : 0 < D)
    (hl : 0 ≤ Real.sqrt D / 4 - trough n) (hu : Real.sqrt D / 4 - trough n ≤ 1/4)
    (z : ℝ) :
    Real.sin (2*phaseAngle D*((D+z)/8)) ≤ -1+1/16+(phaseAngle D/4)^2*z^2 := by
  let a := Real.sqrt D / 4 - trough n
  let b := phaseAngle D/4 * z
  have hd : phaseAngle D * D = Real.sqrt D := by
    rw [phaseAngle,div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity),
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have he : 2*phaseAngle D*((D+z)/8) = trough n + (a+b) := by
    unfold a b
    linarith only [hd]
  have ha : a^2 ≤ 1/16 := by
    exact (pow_le_pow_left₀ hl hu 2).trans_eq (by norm_num)
  rw [he]
  refine (near n (a+b)).trans ?_
  rw [← mul_pow]
  change -1+(a+b)^2/2 ≤ -1+1/16+b^2
  linarith only [ha,sq_nonneg (a-b)]

end Qatlib.Papers.QAOACSP16.MainResults.Collision
