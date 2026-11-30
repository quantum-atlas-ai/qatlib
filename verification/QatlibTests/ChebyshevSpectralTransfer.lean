/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SpectralAlgo.ChebyshevEntry.GappedFilters
import Qatlib.Concepts.SpectralAlgo.ChebyshevEntry.OperatorTransfer
import Mathlib.Tactic.NormNum

/-!
# Chebyshev spectral transfer consumer

An ordinary module checks a two-node Gauss grid, nonzero gap tolerances, a two-dimensional
spectral readout and the query count of an actual one-phase QSP word.
-/

set_option warningAsError true
set_option autoImplicit false

open Qatlib.Concepts.SpectralAlgo.ChebyshevEntry
open Polynomial Polynomial.Chebyshev
open scoped Matrix.Norms.L2Operator

example : (T ℝ 2).eval (gaussNode 2 0) = 0 ∧ (T ℝ 2).eval (gaussNode 2 1) = 0 :=
  ⟨eval_chebyshev_gauss_node (by decide), eval_chebyshev_gauss_node (by decide)⟩

example : gaussSum 2 (fun x => (T ℝ 1).eval x * (T ℝ 1).eval x) = Real.pi / 2 := by
  simpa [chebyshevMass] using gauss_gram (n := 2) (j := 1) (k := 1) (by decide) (by decide)

example : |(reciprocalFilter 2).eval (-1 / 2) - (-1 / 2 : ℝ)⁻¹| ≤ 9 / 8 := by
  have h := reciprocal_filter_error 2 (δ := 1 / 2) (by norm_num) (-1 / 2)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

example : |(windowFilter 2 (-1 / 2) (1 / 2)).eval 0 - 1| ≤
    Qatlib.Concepts.SignalPrimitive.PhaseFrontend.signPolynomialError (1 / 4) 2 := by
  have h := window_filter_error 2 (a := -1 / 2) (b := 1 / 2) (δ := 1 / 4)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) 0 (by constructor <;> norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- Two distinct nonzero eigenvalues in the interior of the spectral interval. -/
private noncomputable def testSpectrum (i : Bool) : ℝ := if i then 1 / 2 else -1 / 2

example : ‖spectralMatrix (1 : Matrix.unitaryGroup Bool ℂ) testSpectrum id -
    spectralMatrix 1 testSpectrum (fun x => x / 2)‖ ≤ 1 / 4 := by
  apply spectral_matrix_error _ _ _ _ (by norm_num)
  intro i
  cases i <;> norm_num [testSpectrum]

example : ‖Matrix.trace ((spectralMatrix (1 : Matrix.unitaryGroup Bool ℂ) testSpectrum id -
    spectralMatrix 1 testSpectrum (fun x => x / 2)) * Matrix.diagonal
      (fun i : Bool => if i then (1 : ℂ) else 0))‖ ≤
    (1 / 4) * Matrix.traceNorm (Matrix.diagonal (fun i : Bool => if i then (1 : ℂ) else 0)) := by
  apply spectral_trace_error _ _ _ _ (by norm_num)
  intro i
  cases i <;> norm_num [testSpectrum]

open Qatlib.Concepts.MatrixAccess.MatrixBackend.RationalQsp.Data
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.QueryWordCore.Circuit

/-- This phase packet has upper response `i x` and uses one signal application. -/
private def singlePhase : PhaseData := ⟨(0, 1), [(1, 0)]⟩

/-- The reference retained series is exactly the first Chebyshev mode. -/
private noncomputable def linearCoefficients (j : ℕ) : ℝ := if j = 1 then 1 else 0

example : adjointQueryCount
    (nativeStandardPhaseWord (1 : Matrix Bool Bool ℂ) 1 singlePhase) = 1 := by
  let U : Matrix Bool Bool ℂ := -1
  have henc : ProjectedUnitaryEncoding U U (1 : Matrix Bool Bool ℂ) 1 := by
    constructor
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp [U]
    · simp [IsIsometry]
    · simp [IsIsometry]
    · simp [compress]
  have hb : ‖gaussianRatComplex singlePhase.base‖ = 1 := by
    simp [singlePhase, gaussianRatComplex]
  have hz : ∀ z ∈ singlePhase.phases, ‖gaussianRatComplex z‖ = 1 := by
    simp [singlePhase, gaussianRatComplex]
  have h := chebyshev_qsp_query_error U U (1 : Matrix Bool Bool ℂ) 1 singlePhase
    2 3 (by decide) (fun j => if j = 2 then 1 / 8 else linearCoefficients j)
    linearCoefficients 0 henc hb hz (by norm_num) (by
      intro x _
      simp [singlePhase, gaussianRatComplex, chebyshevSeries, linearCoefficients, Complex.mul_im])
  simpa [rangeProjector, singlePhase] using h.1.2.1
