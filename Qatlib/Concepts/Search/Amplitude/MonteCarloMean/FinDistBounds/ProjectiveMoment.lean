/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.FiniteEnsembleMeasurement
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contracting the second moment of random pure states

A complex two-copy tensor identity implies all two-observable expectations and
the corresponding weighted measurement map. The input can be a finite
state ensemble or the rotated basis projectors of a randomized measurement.
The latter case gives the measurement frame of [ElbenRandMeas19], Sec. IV.A.
-/

@[expose] public section

namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open scoped BigOperators Kronecker
set_option autoImplicit false
set_option warningAsError true

variable {S : Type} [Fintype S] {D : ℕ}

/-- The standard second tensor moment of a weighted projective ensemble in dimension D. -/
def HasProjectiveMoment (μ : FinDist S) (P : S → Operator D) : Prop :=
  (∑ s, (μ.prob s : ℂ) • (P s ⊗ₖ P s)) =
    (((D : ℂ) * ((D : ℂ) + 1))⁻¹) •
      ((1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) + permMatrix Prod.swap)

/-- Contracting a pair of square matrices with register exchange gives their trace pairing. -/
theorem trace_kron_swap {X : Type*} [Fintype X] [DecidableEq X] (A B : Matrix X X ℂ) :
    ((A ⊗ₖ B) * permMatrix Prod.swap).trace = (A * B).trace := by
  have entry (p : X × X) :
      ((A ⊗ₖ B) * (permMatrix Prod.swap : Matrix (X × X) (X × X) ℂ)) p p =
        A p.1 p.2 * B p.2 p.1 := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (Prod.swap p)]
    · rcases p with ⟨i,j⟩
      simp [permMatrix]
    · intro q hq
      simp [permMatrix, hq]
  simp only [Matrix.trace, Matrix.diag, entry, Fintype.sum_prod_type, Matrix.mul_apply]

/-- The raw tensor assumption implies the product of two actual observable traces,
including its dimension factor and both trace contractions. -/
theorem projective_moment_traces (μ : FinDist S) (P : S → Operator D)
    (h : HasProjectiveMoment μ P) (A B : Operator D) :
    (∑ s, (μ.prob s : ℂ) * (A * P s).trace * (B * P s).trace) =
      (A.trace * B.trace + (A * B).trace) / ((D : ℂ) * ((D : ℂ) + 1)) := by
  have eqn := congrArg (fun M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ =>
    ((A ⊗ₖ B) * M).trace) h
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.mul_add, Matrix.mul_one,
    Matrix.trace_add, trace_kron_swap] at eqn
  convert eqn using 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

/-- If every rotated basis projector has the projective second moment, summing all
basis labels gives the global inverse-frame identity used for purity and overlap. -/
theorem projective_measurement_frame (hD : 0 < D) (μ : FinDist S) (U : S → Operator D)
    (h : ∀ b : Fin D, HasProjectiveMoment μ (fun s => ensembleProjector U (s,b)))
    (A : Operator D) :
    ((D : ℂ) + 1) • ensembleMeasurementMap μ U A = A + A.trace • 1 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro B
  have hpair : (ensembleMeasurementMap μ U A * B).trace =
      ∑ b : Fin D, ∑ s, (μ.prob s : ℂ) * (A * ensembleProjector U (s,b)).trace *
        (B * ensembleProjector U (s,b)).trace := by
    rw [ensembleMeasurementMap_apply, Matrix.sum_mul, Matrix.trace_sum, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm A,
      Matrix.trace_mul_comm B]
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hd1 : (D : ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : D+1 ≠ 0)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,hpair]
  simp_rw [projective_moment_traces μ _ (h _) A B]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  field_simp
  ring

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
