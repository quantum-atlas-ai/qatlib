/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounded skew approximants with strong convergence on Schwartz inputs
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}


/-- Bounded approximants to H. The nth approximant is the
sum of the first n positive powers of I−(I+H)⁻¹. -/
def partialSum (d : ℕ) : ℕ → Hilbert 1 →L[ℂ] Hilbert 1
  | 0 => 0
  | n+1 => partialSum d n + residual d ^ (n+1)

/-- The skew generator of a bounded approximating group. -/
def speed (d n : ℕ) := (-Complex.I/2) • partialSum d n

/-- The complement identity on the original domain. -/
theorem compensation (d : ℕ) (v : Wave 1) :
    residual d (inclusion 1 v) + residual d (inclusion 1 (energyOp d v)) =
      inclusion 1 (energyOp d v) := by
  have hh := residual_range d v
  rw [rangeMap,LinearMap.comp_apply,shiftedWave,LinearMap.add_apply,Module.End.one_apply,
    map_add,map_add] at hh
  exact hh

/-- A telescoping sum gives an exact expression for the
difference from the unbounded operator on Schwartz vectors. -/
theorem partial_identity (d n : ℕ) (v : Wave 1) :
    partialSum d n (inclusion 1 v) =
      inclusion 1 (energyOp d v) - (residual d ^ n) (inclusion 1 (energyOp d v)) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have ht := congrArg (residual d ^ n) (compensation d v)
    rw [map_add,← mul_apply_eq_comp,← mul_apply_eq_comp,← pow_succ] at ht
    rw [partialSum,add_apply,ih,← ht]
    abel

/-- The bounded skew approximants converge to the exact
generator on every input from the dense domain. -/
theorem speed_limit (d : ℕ) (v : Wave 1) :
    Tendsto (fun n => speed d n (inclusion 1 v)) atTop
      (𝓝 (inclusion 1 ((generators (2*d)).sum v))) := by
  have hh := (tendsto_const_nhds (x := inclusion 1 (energyOp d v))).sub
    (strong_decay d (inclusion 1 (energyOp d v)))
  rw [sub_zero] at hh
  rw [generator_eq,LinearMap.smul_apply,map_smul]
  simp only [speed,smul_apply,partial_identity]
  exact hh.const_smul _

/-- Each power of the residual is symmetric for the Hilbert
inner product. -/
theorem residual_power_symm (d n : ℕ) (v w : Hilbert 1) :
    inner ℂ ((residual d ^ n) v) w = inner ℂ v ((residual d ^ n) w) := by
  induction n generalizing v w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,residual_symmetric,ih,← mul_apply_eq_comp,← pow_succ,← pow_succ']

/-- The real polynomials defining the approximants are symmetric. -/
theorem partial_symm (d n : ℕ) (v w : Hilbert 1) :
    inner ℂ (partialSum d n v) w = inner ℂ v (partialSum d n w) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [partialSum,add_apply,add_apply,inner_add_left,inner_add_right,ih,residual_power_symm]

/-- Including the physical coefficient gives a bounded skew
operator on the full space. -/
theorem speed_skew (d n : ℕ) : Skew (speed d n).toLinearMap := by
  intro v w
  change inner ℂ v ((-Complex.I/2) • partialSum d n w) =
    -inner ℂ ((-Complex.I/2) • partialSum d n v) w
  rw [inner_smul_right,inner_smul_left,partial_symm]
  simp [map_ofNat]
  ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
