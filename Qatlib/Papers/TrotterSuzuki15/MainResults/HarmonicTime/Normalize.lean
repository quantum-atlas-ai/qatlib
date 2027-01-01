/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Images
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalization of measured ladder images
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

/-- Transfer a calculation on an unnormalized rung to its
normalized Hermite vector without extracting square roots. -/
theorem normalize (T : Operator (Wave 1)) {a : ℝ} (n : ℕ)
    (h : inner ℂ (T (rung n)) (T (rung n)) = (a:ℂ)*(2^n*n.factorial)) :
    ‖T (mode n)‖^2 = a := by
  have he : ‖T (rung n)‖^2 = a * ‖rung n‖^2 := by
    rw [norm_sq]
    apply Complex.ofReal_injective
    rw [inner_self_eq_norm_sq_to_K] at h
    push_cast
    exact h
  have hn : 0 < ‖rung n‖^2 := by rw [norm_sq]; positivity
  obtain ⟨c,hc⟩ := proportional n
  rw [hc,map_smul,norm_smul,norm_smul,(number_mode n).1,mul_one,mul_pow,mul_comm a] at he
  rw [hc,norm_smul,(number_mode n).1,mul_one] at hn
  exact mul_left_cancel₀ hn.ne' he

/-- Divide a measured image by the actual input norm to test
the corresponding normalized superposition. -/
theorem unit_image (T : Operator (Wave 1)) {a b : ℝ} (ha : ‖f‖^2 = a)
    (hb : ‖T f‖^2 = b) : ‖T (unitWave f)‖^2 = b/a := by
  rw [unitWave,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    mul_pow,inv_pow,ha,hb,div_eq_mul_inv,mul_comm]

end Height

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
