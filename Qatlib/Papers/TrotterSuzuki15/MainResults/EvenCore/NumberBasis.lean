/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Vacuum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized ladder of physical number states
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
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0


/-- Normalize a nonzero wave without changing its phase. -/
def unitWave (f : Wave 1) := ((‖f‖:ℂ)⁻¹) • f

/-- Unit length in the physical norm. -/
theorem unit_length (h : f ≠ 0) : ‖unitWave f‖ = 1 := by
  rw [unitWave,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Repeated creation on the Gaussian, normalizing at each step. -/
def mode : ℕ → Wave 1
  | 0 => unitWave gaussianWave
  | n+1 => unitWave (up (mode n))

/-- The ground state is annihilated by the lowering operator. -/
theorem mode_down : down (mode 0) = 0 := by
  rw [mode,unitWave,map_smul,gaussian_down,smul_zero]

/-- Creation preserves nonvanishing. -/
theorem up_nonzero (h : f ≠ 0) : up f ≠ 0 := by
  apply norm_pos_iff.mp
  by_contra! hv
  have hh := le_antisymm hv (norm_nonneg _)
  have hb := up_norm f
  rw [hh] at hb
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h),sq_nonneg ‖down f‖]

/-- The unnormalized raising operation increases the harmonic
eigenvalue by two. -/
theorem next_energy (h : Number n f) :
    energyOp 1 (up f) = ((2*((n+1:ℕ):ℝ)+1:ℝ):ℂ) • up f := by
  have he := up_down (up f)
  rw [down_up,h.2,map_add,map_smul] at he
  rw [← sub_add_cancel (energyOp 1 (up f)) (up f),← he,Nat.cast_succ]
  push_cast
  module

/-- The normalized ladder consists of physical number states,
starting at the oscillator ground energy. -/
theorem number_mode (n : ℕ) : Number n (mode n) := by
  induction n with
  | zero =>
    refine ⟨unit_length gaussian_nonzero,?_⟩
    have h := up_down (mode 0)
    rw [mode_down,map_zero,eq_comm,sub_eq_zero] at h
    simp [h]
  | succ n ih =>
    have hn : mode n ≠ 0 := norm_ne_zero_iff.mp (by rw [ih.1];exact one_ne_zero)
    refine ⟨unit_length (up_nonzero hn),?_⟩
    rw [mode,unitWave,map_smul,next_energy ih,smul_comm]

/-- Creation on a given mode is a positive multiple of the
next one. -/
theorem mode_up (n : ℕ) : up (mode n) = (‖up (mode n)‖:ℂ) • mode (n+1) := by
  have hn : mode n ≠ 0 := norm_ne_zero_iff.mp (by rw [(number_mode n).1];exact one_ne_zero)
  have he : (‖up (mode n)‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (up_nonzero hn))
  rw [mode,unitWave,← mul_smul,mul_inv_cancel₀ he,one_smul]

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
