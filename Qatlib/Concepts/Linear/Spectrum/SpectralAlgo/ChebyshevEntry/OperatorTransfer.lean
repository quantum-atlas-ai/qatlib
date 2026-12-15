/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Spectrum.SpectralAlgo.ChebyshevEntry.GaussSampling
public import Qatlib.Concepts.Linear.Access.MatrixAccess.RationalQsp.NativeStandardPhaseWord
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral error and finite QSP transfer

A scalar error bound on a supplied spectrum controls the Euclidean operator norm, state-vector
error, and trace readout in any orthonormal eigenbasis. A separate transfer theorem combines
Chebyshev coefficient errors with the response error of a supplied finite QSP phase packet.
It uses the existing projected-unitary encoding and charges the emitted oracle queries.
Phase finding and its complexity are outside this interface.
-/

@[expose] public section

namespace Qatlib.Concepts.SpectralAlgo.ChebyshevEntry

open Matrix
open Qatlib.Concepts.BlockEncoding
open scoped BigOperators Matrix.Norms.L2Operator

/-- Spectral evaluation in the orthonormal basis given by the columns of `V`, with eigenvalues
`eigenvalues`. The scalar function only needs to be evaluated at those eigenvalues. -/
noncomputable def spectralMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix.unitaryGroup ι ℂ) (eigenvalues : ι → ℝ) (f : ℝ → ℝ) : Matrix ι ι ℂ :=
  (V : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (f (eigenvalues i) : ℂ)) *
    (V : Matrix ι ι ℂ)ᴴ

/-- A scalar error bound at the eigenvalues transfers with constant one to the Euclidean
operator norm in any common orthonormal eigenbasis. -/
theorem spectral_matrix_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix.unitaryGroup ι ℂ) (eigenvalues : ι → ℝ) (f g : ℝ → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i, |f (eigenvalues i) - g (eigenvalues i)| ≤ ε) :
    ‖spectralMatrix V eigenvalues f - spectralMatrix V eigenvalues g‖ ≤ ε := by
  let D : Matrix ι ι ℂ := diagonal fun i => Complex.ofReal (f (eigenvalues i) - g (eigenvalues i))
  have hD : ‖D‖ ≤ ε := by
    dsimp only [D]
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hε).mpr
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h
  have he : spectralMatrix V eigenvalues f - spectralMatrix V eigenvalues g =
      (V : Matrix ι ι ℂ) * D * (V : Matrix ι ι ℂ)ᴴ := by
    have hd : D = diagonal (fun i => (f (eigenvalues i) : ℂ)) -
        diagonal (fun i => (g (eigenvalues i) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [D]
      · simp only [D, Matrix.sub_apply, diagonal_apply_ne _ hij, sub_zero]
    simp only [spectralMatrix, hd, mul_sub, sub_mul]
  have hV := Qatlib.Concepts.BlockEncoding.Encoding.unitary_norm_le_one V.property
  have hV' : ‖(V : Matrix ι ι ℂ)ᴴ‖ ≤ 1 := by
    rwa [l2_opNorm_conjTranspose]
  rw [he]
  calc
    _ ≤ (‖(V : Matrix ι ι ℂ)‖ * ‖D‖) * ‖(V : Matrix ι ι ℂ)ᴴ‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ε) * 1 := by gcongr
    _ = ε := by ring

/-- The error on a state vector scales by its Euclidean norm, including unnormalized inputs. -/
theorem spectral_vector_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix.unitaryGroup ι ℂ) (eigenvalues : ι → ℝ) (f g : ℝ → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i, |f (eigenvalues i) - g (eigenvalues i)| ≤ ε)
    (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (spectralMatrix V eigenvalues f - spectralMatrix V eigenvalues g) v‖ ≤ ε * ‖v‖ := by
  let E := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
    (spectralMatrix V eigenvalues f - spectralMatrix V eigenvalues g)
  have hE : ‖E‖ ≤ ε := by
    dsimp only [E]
    rw [l2_opNorm_toEuclideanCLM]
    exact spectral_matrix_error V eigenvalues f g hε h
  exact (ContinuousLinearMap.le_opNorm E v).trans
    (mul_le_mul_of_nonneg_right hE (norm_nonneg v))

/-- In a trace readout against `ρ`, scalar spectral error is amplified by at most the
Schatten one-norm of `ρ`. -/
theorem spectral_trace_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix.unitaryGroup ι ℂ) (eigenvalues : ι → ℝ) (f g : ℝ → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i, |f (eigenvalues i) - g (eigenvalues i)| ≤ ε) (ρ : Matrix ι ι ℂ) :
    ‖Matrix.trace ((spectralMatrix V eigenvalues f - spectralMatrix V eigenvalues g) * ρ)‖ ≤
      ε * Matrix.traceNorm ρ :=
  (Matrix.abs_trace_le_traceNorm _).trans
    ((Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
      (mul_le_mul_of_nonneg_right (spectral_matrix_error V eigenvalues f g hε h)
        (Matrix.traceNorm_nonneg ρ)))

open Qatlib.Concepts.MatrixAccess.MatrixBackend.RationalQsp.Data
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.QueryWordCore.Circuit

/-- A unit Gaussian-rational QSP packet certified against the retained series implements the full
series up to the response tolerance, retained coefficient error and omitted coefficient mass.
Each phase contributes one oracle query. The odd word evaluates on the original oracle and the
even word uses the adjoint oracle and swapped projector order. -/
theorem chebyshev_qsp_query_error
    {H I O : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (A : Matrix O I ℂ) (U : Matrix H H ℂ) (L : Matrix H O ℂ) (R : Matrix H I ℂ)
    (data : PhaseData) (d m : ℕ) (hd : d ≤ m) (c a : ℕ → ℝ) (η : ℝ)
    (henc : ProjectedUnitaryEncoding A U L R)
    (hb : ‖gaussianRatComplex data.base‖ = 1)
    (hz : ∀ z ∈ data.phases, ‖gaussianRatComplex z‖ = 1)
    (hη : 0 ≤ η)
    (hresponse : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |((standardResponseP (gaussianRatComplex data.base)
        (data.phases.map gaussianRatComplex)).eval (x : ℂ)).im -
        (chebyshevSeries d a).eval x| ≤ η) :
    let oddWord := nativeStandardPhaseWord (rangeProjector R) (rangeProjector L) data
    let evenWord := nativeStandardPhaseWord (rangeProjector L) (rangeProjector R) data
    let ε := η + ((∑ j ∈ Finset.range d, |c j - a j|) + ∑ j ∈ Finset.Ico d m, |c j|)
    (WellFormedAdjointCircuit oddWord ∧ adjointQueryCount oddWord = data.phases.length ∧
      adjointGateCount oddWord = data.phases.length + 1) ∧
    (WellFormedAdjointCircuit evenWord ∧ adjointQueryCount evenWord = data.phases.length ∧
      adjointGateCount evenWord = data.phases.length + 1) ∧
    (data.phases.length % 2 = 1 →
      BlockEncoding (oddSingularTransform A (fun x => Complex.ofReal ((chebyshevSeries m c).eval x)))
        (evaluate (parallelOracle U) oddWord) (averageFrame L) (averageFrame R) 1 ε) ∧
    (data.phases.length % 2 = 0 →
      BlockEncoding (rightSingularTransform A (fun x => Complex.ofReal ((chebyshevSeries m c).eval x)))
        (evaluate (parallelOracle Uᴴ) evenWord) (averageFrame R) (averageFrame R) 1 ε) := by
  dsimp only
  have hε : 0 ≤ η + ((∑ j ∈ Finset.range d, |c j - a j|) +
      ∑ j ∈ Finset.Ico d m, |c j|) := by positivity
  obtain ⟨hw, hq, hg, hoddResult, hevenResult⟩ :=
    native_standard_phase_word_transform A U L R data
      (chebyshevSeries m c).eval _ henc hb hz hε (by
        intro x hx
        exact (abs_sub_le _ ((chebyshevSeries d a).eval x) _).trans
          (add_le_add (hresponse x hx)
            (by rw [abs_sub_comm]; exact chebyshev_series_truncation_error d m hd c a x hx)))
  have hevenWF := native_standard_phase_word_wellFormed (rangeProjector L) (rangeProjector R)
    data (rangeProjector_isOrthogonalProjector henc.left_isometry)
    (rangeProjector_isOrthogonalProjector henc.right_isometry) hb hz
  have hevenCount := native_standard_phase_word_counts (rangeProjector L) (rangeProjector R) data
  exact ⟨⟨hw, hq, hg⟩, ⟨hevenWF, hevenCount⟩, hoddResult, hevenResult⟩

end Qatlib.Concepts.SpectralAlgo.ChebyshevEntry
