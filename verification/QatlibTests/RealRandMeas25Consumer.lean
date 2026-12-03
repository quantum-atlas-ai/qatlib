/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.RealRandMeas25.OrthogonalFrame
public import Qatlib.Papers.RealRandMeas25.SchmidtWitness
import Mathlib.Tactic.NormNum

/-!
# Finite consumers of the real shadow frame

Use the real frame on its actual Born record law and check its insensitivity
to the transpose-antisymmetric component of an operator.
-/

public section

namespace QatlibDevTests.RealRandMeas25Consumer

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.RealRandMeas25.OrthogonalFrame
open Qatlib.Papers.RealRandMeas25.SchmidtWitness
open scoped BigOperators

/-- The global real inverse reconstructs a transpose-fixed state with the physical Born weights. -/
theorem use_real_snapshot {S : Type} [Fintype S] {D : ℕ} (hD : 0 < D)
    (p : FinDist S) (U : S → Operator D) (hU : ∀ a, U a ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (h : ∀ b : Fin D, HasRealProjectiveMoment p (fun s => ensembleProjector U (s, b)))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (hreal : ρ.transpose = ρ) :
    (∑ o : S × Fin D, ((ensembleRecordLaw p U hU ρ hρ).prob o : ℂ) • realSnapshot U o) = ρ :=
  real_snapshot_unbiased hD p U hU h ρ hρ hreal

/-- A transpose-antisymmetric perturbation leaves the real frame image unchanged. -/
theorem use_skew_insensitivity {S : Type} [Fintype S] {D : ℕ} (hD : 0 < D)
    (p : FinDist S) (U : S → Operator D)
    (h : ∀ b : Fin D, HasRealProjectiveMoment p (fun s => ensembleProjector U (s, b)))
    (A K : Operator D) (hskew : K.transpose = -K) :
    ensembleMeasurementMap p U (A + K) = ensembleMeasurementMap p U A := by
  rw [map_add, real_frame_skew_kernel hD p U h K hskew, add_zero]

/-- The qutrit witness fourth-power sum is strictly below the rank-one budget envelope. -/
theorem use_moment_gap (τ : Fin 5 → ℝ) (hn : ∀ i, 0 ≤ τ i)
    (hbudget : (∑ i, τ i) ≤ 2) (hsecond : (∑ i, τ i ^ 2) = 3) :
    (∑ i, realSpectrum i ^ 4) < ∑ i, τ i ^ 4 := by
  rw [rank_two_witness.2.2.2]
  exact (by norm_num : (3 : ℝ) < 27 / 4).trans_le
    (rank_one_moment_lower τ hn hbudget hsecond)

end QatlibDevTests.RealRandMeas25Consumer
