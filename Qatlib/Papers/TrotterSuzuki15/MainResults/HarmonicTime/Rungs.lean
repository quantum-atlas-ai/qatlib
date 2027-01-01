/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unnormalized Hermite vectors for exact height tests
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}
open EvenCore.Population
open scoped Real
namespace Height
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
variable {f g : Wave 1}

/-- Hermite vectors before normalizing after creation. This
choice makes all subsequent squared norms rational. -/
def rung : ℕ → Wave 1
  | 0 => mode 0
  | n+1 => up (rung n)

/-- Each raw rung is proportional to the physical normalized mode. -/
theorem proportional (n : ℕ) : ∃ c : ℂ, rung n = c • mode n := by
  induction n with
  | zero => exact ⟨1,(one_smul ℂ _).symm⟩
  | succ n ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨c * ‖up (mode n)‖,by
      rw [rung,h,map_smul,mul_smul]
      exact congrArg (fun f : Wave 1 => c • f) (mode_up n)⟩

/-- Twice the energy on every rung is 2n+1. -/
theorem energy (n : ℕ) : energyOp 1 (rung n) = (2*(n:ℂ)+1) • rung n := by
  obtain ⟨c,h⟩ := proportional n
  rw [h,map_smul,(number_mode n).2,smul_comm]
  push_cast
  rfl

/-- The lowering coefficient is 2(n+1) on the raw ladder. -/
theorem lower (n : ℕ) : down (rung (n+1)) = (2*((n:ℂ)+1)) • rung n := by
  rw [rung,down_up,energy]
  module

/-- Exact squared length and orthogonality on the raw ladder. -/
theorem pairing (m n : ℕ) :
    inner ℂ (rung m) (rung n) = if m = n then (2:ℂ)^n*n.factorial else 0 := by
  split_ifs with he
  · subst m
    induction n with
    | zero =>
      rw [rung,inner_self_eq_norm_sq_to_K,(number_mode 0).1]
      norm_num
    | succ n ih =>
      rw [rung,adjoint_up,← show rung (n+1) = up (rung n) by rfl,lower,
        inner_smul_left,ih,pow_succ,Nat.factorial_succ]
      push_cast
      simp only [map_mul,map_add,map_ofNat,map_natCast,map_one]
      ring
  obtain ⟨c,hc⟩ := proportional m
  obtain ⟨b,hb⟩ := proportional n
  rw [hc,hb,inner_smul_left,inner_smul_right,orthonormal_mode.2 he,mul_zero,mul_zero]

/-- A coefficient-free squared norm for every raw rung. -/
theorem norm_sq (n : ℕ) : ‖rung n‖^2 = (2:ℝ)^n*n.factorial := by
  have h := pairing n n
  rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by push_cast; exact h)


end Height

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
