/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.NumberPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Solving the creation equation on compact tests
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


/-- A Gaussian-weighted integral on the compact smooth tests. -/
def weightedMass : Packet →ₗ[ℂ] ℂ := mass.comp (times bell bell_smooth)

/-- The integrating factor for the inhomogeneous creation equation. -/
def integrating (x : ℝ) := Real.exp (x^2/2)

/-- The inverse Gaussian is smooth on the line. -/
theorem integrating_smooth : ContDiff ℝ ∞ integrating :=
  ((contDiff_id.pow 2).div_const 2).exp

/-- First derivative of the integrating factor. -/
theorem integrating_diff (x : ℝ) : deriv integrating x = x*integrating x := by
  unfold integrating
  apply HasDerivAt.deriv
  convert (((hasDerivAt_id' x).pow 2).div_const 2).exp using 1
  simp only [Pi.pow_apply]
  ring

/-- The product of the two scalar integrating factors is one. -/
theorem integrating_cancel (x : ℝ) : (integrating x:ℂ)*(bell x:ℂ) = 1 := by
  rw [← Complex.ofReal_mul,integrating,bell,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,Complex.ofReal_one]

/-- Every compact test with vanishing Gaussian moment has a
smooth, compactly supported preimage under creation. -/
theorem solve_up (v : Packet) (h : weightedMass v = 0) :
    ∃ f : Wave 1, up f = lift v := by
  obtain ⟨u,hu⟩ := EvenCore.primitive (times bell bell_smooth v) h
  refine ⟨-lift (times integrating integrating_smooth u),?_⟩
  rw [map_neg,up,LinearMap.sub_apply,lift_derivative,neg_sub]
  apply Wave.ext
  intro x
  rw [Coupled.Schrodinger.sub_eval,position_eval,lift_apply,lift_apply,lift_apply,
    times_diff,times_eval,integrating_diff,hu,times_eval,Complex.ofReal_mul,← mul_assoc,
    integrating_cancel,one_mul]
  ring

/-- If a compact test is in the kernel of the Gaussian moment,
then its physical pairing with any vector orthogonal to the
creation range is zero. -/
theorem pairing_zero (h : ∀ f : Wave 1, inner ℂ z (inclusion 1 (up f)) = 0)
    (v : Packet) (hv : weightedMass v = 0) : inner ℂ z (includeTest v) = 0 := by
  obtain ⟨u,hu⟩ := solve_up v hv
  change inner ℂ z (inclusion 1 (lift v)) = 0
  rw [← hu,h]

/-- Gaussian orthogonality to every raised vector. -/
theorem ground_orthogonal (f : Wave 1) :
    inner ℂ (inclusion 1 (mode 0)) (inclusion 1 (up f)) = 0 := by
  change inner ℂ (mode 0) (up f) = 0
  rw [adjoint_up,mode_down,inner_zero_left]

/-- Some test pairs nontrivially with the normalized vacuum. -/
theorem detects_ground :
    ∃ v : Packet, inner ℂ (inclusion 1 (mode 0)) (includeTest v) ≠ 0 := by
  by_contra! h
  have he : inner ℂ (inclusion 1 (mode 0)) (inclusion 1 (mode 0)) = 0 :=
    include_dense.induction_on (p := fun w => inner ℂ (inclusion 1 (mode 0)) w = 0)
      _ (isClosed_eq (continuous_const.inner continuous_id) continuous_const) h
  rw [inner_self_eq_norm_sq_to_K,(number_mode 0).norm] at he
  simp at he

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
