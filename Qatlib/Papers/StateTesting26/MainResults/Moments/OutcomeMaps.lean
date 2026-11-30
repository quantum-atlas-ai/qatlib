/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StateTesting26.MainResults.Moments.EstimatorMoments
public import Qatlib.Papers.StateTesting26.MainResults.Model.StateModel
import QuantumInfo.Channels.Dual
import Mathlib.Tactic.FieldSimp

/-!
# Outcome densities and the one-register estimator

[WadhwaChen2026StateTesting], Definitions 2.3, 3.4, and 3.6, specify
trace weights for the uniform and Hayashi measurements and an affine estimator.
The densities below are pointwise weights. The proofs establish nonnegativity
and algebraic identities for the first and second moment expressions.
They leave the underlying probability laws and expectation identities open.
The Hayashi weight uses the dimension of the symmetric subspace at the
chosen copy count, as in Definition 3.4.
-/

@[expose] public section

namespace Qatlib.Papers.StateTesting26.MainResults.Moments

open Qatlib.Papers.StateTesting26.MainResults.Model
open Qatlib.Papers.StateTesting26.MainResults.Moments
open scoped ComplexOrder

noncomputable section

/-- The pointwise uniform-POVM weight of an outcome projector against a state. -/
def uniformDensity {d : ℕ} (ρ : QState d) (P : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (d : ℝ) * (P * ρ.m).trace.re

/-- Positive semidefinite outcome operators give nonnegative uniform weights. -/
theorem uniformDensity_nonneg {d : ℕ} (ρ : QState d) {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosSemidef) : 0 ≤ uniformDensity ρ P :=
  mul_nonneg (Nat.cast_nonneg d) (Complex.nonneg_iff.mp (hP.trace_mul_nonneg ρ.psd)).1

/-- Evaluating the uniform weight at the identity uses the state's unit trace. -/
theorem uniformDensity_one {d : ℕ} (ρ : QState d) : uniformDensity ρ 1 = d := by
  simp [uniformDensity, ρ.tr']

/-- The pointwise Hayashi-POVM weight with the symmetric-subspace dimension
at copy count `m + 1`. -/
def hayashiDensity {d m : ℕ}
    (ψ Q : Matrix (Fin (m + 1) → Fin d) (Fin (m + 1) → Fin d) ℂ) : ℝ :=
  (dimSym d (m + 1) : ℝ) * (Q * ψ).trace.re

/-- The Hayashi weight is nonnegative when the state and outcome operators are positive semidefinite. -/
theorem hayashiDensity_nonneg {d m : ℕ}
    {ψ Q : Matrix (Fin (m + 1) → Fin d) (Fin (m + 1) → Fin d) ℂ}
    (hψ : ψ.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ hayashiDensity (m := m) ψ Q :=
  mul_nonneg (Nat.cast_nonneg _) (Complex.nonneg_iff.mp (hQ.trace_mul_nonneg hψ)).1

/-- The AGP affine estimator acts on one register, with an independent copy count `n`. -/
def agpMap {d n : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (((d : ℝ) + n) / (n : ℝ)) • X - ((n : ℝ)⁻¹) • 1

/-- Restricting the public affine estimator to an embedded one-register basis commutes
with applying the one-register map. The embedding preserves the identity term. -/
theorem agpMap_submatrix_agpEstimator {d n : ℕ} (e : Fin d ↪ (Fin n → Fin d))
    (P : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    agpMap (n := n) (P.submatrix e e) = (agpEstimator P).submatrix e e := by
  have hOne := Matrix.submatrix_one_embedding (α := ℂ) e
  ext i j
  simp only [agpMap, agpEstimator, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply]
  rw [show (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (e i) (e j) =
    (1 : Matrix (Fin d) (Fin d) ℂ) i j from congrFun (congrFun hOne i) j]

/-- The affine estimator inverts the Hayashi first-moment expression and returns its
one-register marginal. This identity applies to the explicit expression of Eq. (3.3). -/
theorem agpMap_hayashiFirstMoment {d m : ℕ}
    (ψ : Matrix (Fin (m + 1) → Fin d) (Fin (m + 1) → Fin d) ℂ) :
    agpMap (n := m + 1) (hayashiFirstMoment (m := m) ψ) = reduceFirst (m := m) ψ := by
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdn : (0 : ℝ) < (d : ℝ) + ((m : ℝ) + 1) := by positivity
  simp only [agpMap, hayashiFirstMoment, Nat.cast_add, Nat.cast_one]
  rw [smul_add, smul_smul, smul_smul]
  have hId : ((d : ℝ) + ((m : ℝ) + 1)) / ((m : ℝ) + 1) *
      ((d : ℝ) + ((m : ℝ) + 1))⁻¹ = ((m : ℝ) + 1)⁻¹ := by
    field_simp
  have hReduced : ((d : ℝ) + ((m : ℝ) + 1)) / ((m : ℝ) + 1) *
      (((m : ℝ) + 1) / ((d : ℝ) + ((m : ℝ) + 1))) = 1 := by
    field_simp
  rw [hId, hReduced, one_smul, add_comm, add_sub_cancel_right]

/-- With a one-dimensional purifying register, the public reduced second-moment
expression specializes to the AGP second-moment expression on the two marginals. -/
theorem conditionalSecondMoment_one_eq_agpSecondMoment {d m : ℕ}
    (ψ : Matrix (Fin (m + 2) → Fin d) (Fin (m + 2) → Fin d) ℂ) :
    conditionalSecondMoment (reduceFirst (m := m + 1) ψ) (reduceFirstTwo ψ) 1 (m + 2) =
      agpSecondMoment ψ := by
  simp only [conditionalSecondMoment, agpSecondMoment, Nat.mul_one, Nat.cast_one, one_div,
    one_pow]

end

end Qatlib.Papers.StateTesting26.MainResults.Moments
