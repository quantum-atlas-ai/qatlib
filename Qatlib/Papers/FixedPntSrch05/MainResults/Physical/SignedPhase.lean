/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.PhaseBridge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two signs of the source and target phase

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Papers.QuantumSearch05.MainResults
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
variable [Fintype I] [DecidableEq I] {U P : Matrix I I ℂ} {ψ : QState I}

namespace Phase

/-- Positive and negative π/3. -/
def root (b : Bool) := if b then piThird else star piThird

/-- The signs agree with the exponential convention of both papers. -/
theorem signs :
    root true = Complex.exp (((Real.pi/3:ℝ):ℂ)*Complex.I) ∧
    root false = Complex.exp (-(((Real.pi/3:ℝ):ℂ)*Complex.I)) :=
  ⟨Recovery.phase_exp,Recovery.negative_exp⟩

/-- The roots add to one. -/
theorem add_roots : piThird + star piThird = 1 := by
  have hp : piThird ≠ 0 := by
    intro h
    have he := Recovery.phase_cancel
    simp [h] at he
  apply mul_left_cancel₀ hp
  linear_combination piThird_sub_sq + Recovery.phase_cancel

/-- Either order of opposite roots gives the same cancellation. -/
theorem opposite (b : Bool) :
    root b + root (!b) = 1 ∧ root b * root (!b) = 1 := by
  cases b
  · exact ⟨(add_comm _ _).trans add_roots,(mul_comm _ _).trans Recovery.phase_cancel⟩
  · exact ⟨add_roots,Recovery.phase_cancel⟩

/-- Projector phase gate. Negative sign is implemented by the inverse. -/
def shift (b : Bool) (P : Matrix I I ℂ) :=
  if b then sourcePhaseShift P else (sourcePhaseShift P)ᴴ

/-- Both signs are unitary on an orthogonal projector. -/
theorem signed_unitary (b : Bool) (hp : IsOrthogonalProjector P) :
    shift b P ∈ unitaryGroup I ℂ := by
  have hh : sourcePhaseShift P ∈ unitaryGroup I ℂ := LCUFixedPoint.phase_unitary hp
  cases b
  · exact Unitary.star_mem hh
  · exact hh

/-- A phase with either sign is an affine polynomial in the same projector. -/
theorem affine (b : Bool) (hp : IsOrthogonalProjector P) :
    shift b P = 1 + (root b-1) • P := by
  cases b
  · change (1 + (piThird-1) • P)ᴴ = 1 + (star piThird - 1) • P
    rw [conjTranspose_add,conjTranspose_one,conjTranspose_smul,
      show Pᴴ = P from hp.2,star_sub,star_one]
  · rfl

/-- Conjugating a signed source phase moves it to the prepared vector. -/
theorem conjugate (b : Bool) (hu : U ∈ unitaryGroup I ℂ) (s : I) :
    U * shift b (outerProduct (Ket s)) * Uᴴ =
      1 + (root b-1) • outerProduct (U *ᵥ Ket s) := by
  have he := Matrix.mem_unitaryGroup_iff.mp hu
  rw [star_eq_conjTranspose] at he
  rw [affine _ (isOrthogonalProjector_outerProduct (normalized_ket s)),Matrix.mul_add,
    Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,he,Matrix.smul_mul,transport]
  rfl

end Phase

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
