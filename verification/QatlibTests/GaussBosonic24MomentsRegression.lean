/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GaussBosonic24.GateUniversal.RealifiedReadout
import Qatlib.Papers.GaussBosonic24.MomentPropagate.CovarianceFlow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite Gaussian moment and realification regression

The consumer exercises a nontrivial phase on a normalized two-mode input,
and passive and active evolution of an anisotropic one-mode covariance.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix
open Qatlib.Papers.GaussBosonic24.GateUniversal
open Qatlib.Papers.GaussBosonic24.MomentPropagate

private noncomputable def phaseGate : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![Complex.I, 1]

private noncomputable def amplitudes : Fin 2 → ℂ :=
  ![(1 + Complex.I) / 2, (1 - Complex.I) / 2]

example : realifyVector (phaseGate *ᵥ amplitudes) =
    realifyMatrix phaseGate *ᵥ realifyVector amplitudes :=
  realify_mulVec phaseGate amplitudes

example : (realifyMatrix phaseGate)ᵀ * realifyMatrix phaseGate = 1 := by
  have hphase : phaseGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [phaseGate, Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i
    fin_cases i <;> simp [Unitary.mem_iff, Complex.I_mul_I]
  exact (realify_orthogonal hphase).1

example : (∀ i, realifyVector amplitudes (Sum.inl i) ^ 2 +
    realifyVector amplitudes (Sum.inr i) ^ 2 = ‖amplitudes i‖ ^ 2) ∧
    ‖(WithLp.toLp 2 (realifyVector amplitudes) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))‖ =
      ‖(WithLp.toLp 2 amplitudes : EuclideanSpace ℂ (Fin 2))‖ :=
  realify_mode_weights amplitudes

private noncomputable def symplecticForm : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

private noncomputable def pairingForm : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

private noncomputable def initialCovariance : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 0; 0, 3]

/-- The canonical form on one mode is skew. -/
private theorem symplecticForm_skew : symplecticFormᵀ = -symplecticForm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [symplecticForm]

/-- The pairing form on one mode is symmetric. -/
private theorem pairingForm_symmetric : pairingFormᵀ = pairingForm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pairingForm]

example : let S := momentPropagator symplecticForm pairingForm 1
    S * symplecticForm * Sᵀ = symplecticForm :=
  moment_propagator_symplectic symplecticForm_skew pairingForm_symmetric 1

example : let S := momentPropagator symplecticForm 1 1
    trace (S * initialCovariance * Sᵀ) = trace initialCovariance :=
  (passive_covariance_similarity symplecticForm_skew (by simp)
    (by simp) initialCovariance 1).2

example : let S := momentPropagator symplecticForm pairingForm 1
    S * initialCovariance * Sᵀ = S * initialCovariance * S := by
  apply pairing_covariance_sandwich symplecticForm_skew pairingForm_symmetric
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pairingForm, symplecticForm, Matrix.mul_apply, Fin.sum_univ_two]
