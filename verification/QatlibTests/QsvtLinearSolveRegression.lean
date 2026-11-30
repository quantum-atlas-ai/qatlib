/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QsvtCore.LinearSystems.QlsQsvtDefs
public import Qatlib.Concepts.QsvtCore.LinearSystems.QlsQsvt
public import Qatlib.Papers.QSingValue19.Implementation.QlsQsvt
public meta import Mathlib.Basic.Real.Basic
public meta import Qatlib.Concepts.QsvtCore.LinearSystems.QlsQsvtDefs

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.QueryWordCore.HamiltonianQuery Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SignalPrimitive.SparseSim
open Qatlib.Papers.QSingValue19.Implementation

/-!
# Strict regression for the QSVT linear-system construction — the threshold linear-system consumer

Source arXiv:1806.01838v1 (Gilyén–Su–Low–Wiebe 2019), printed Definition 24
(p. 26) and Theorem 41 / Eq. (48) (pp. 37–38).

This file is the strict consumer of the construction in
`Qatlib.Concepts.QsvtCore.LinearSystems.QlsQsvt`.  It

* builds a concrete projected unitary encoding of a rectangular system and
  its rank-deficient sibling, and instantiates the endpoint `g40_endpoint` on
  both, so the same word, ledger, sector transport and success branch are
  consumed on a real encoded system;
* runs the readout program of the closed threshold sector on nontrivial
  spectral data that covers the kernel, the open mid band, the threshold
  stratum `σ = δ`, the band above the threshold and a repeated value, and on
  the empty and all-kernel degenerate inputs;
* evaluates the measured access ledger of the actual source word on the
  empty, the single-element and the three-element phase list.

The measured ledger values printed by the `#eval` commands below are
`(0, 0, 0, 0)`, `(1, 0, 2, 1)` and `(3, 2, 4, 3)`: data calls, `P` accesses,
`Q` accesses and phase macros.
-/

set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
noncomputable section

namespace QatlibTests.QsvtLinearSolveRegression
namespace QsvtLinearSolve

open SignalProcessing Polynomial Matrix
open scoped Matrix.Norms.L2Operator

/-! ## A concrete projected unitary encoding -/

/-- The `2 × 2` swap unitary used as the workspace operator. -/
def swapUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i.val + j.val = 1 then 1 else 0

/-- The workspace frame onto the first basis vector. -/
def frameE0 : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i j => if i.val = 0 then (if j.val = 0 then 1 else 0) else 0

/-- The workspace frame onto the second basis vector. -/
def frameE1 : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i j => if i.val = 1 then (if j.val = 0 then 1 else 0) else 0

/-- The swap unitary is involutive, hence unitary. -/
theorem swapUnitary_mul_adjoint : swapUnitary * swapUnitaryᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- The swap unitary lies in the unitary group. -/
theorem swapUnitary_mem_unitary : swapUnitary ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa only [Matrix.star_eq_conjTranspose] using swapUnitary_mul_adjoint

/-- The first frame is an isometry. -/
theorem isIsometry_frameE0 : IsIsometry frameE0 := by
  ext i j
  fin_cases i ; fin_cases j ;
    simp [frameE0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- The second frame is an isometry. -/
theorem isIsometry_frameE1 : IsIsometry frameE1 := by
  ext i j
  fin_cases i ; fin_cases j ;
    simp [frameE1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- The two frames around the swap unitary compress to the `1 × 1` identity,
the non-degenerate rectangular instance. -/
theorem compress_frame_swap :
    compress frameE0 swapUnitary frameE1 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i ; fin_cases j ;
    simp [compress, frameE0, frameE1, swapUnitary, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- The same workspace with both frames on the first basis vector compresses
to the zero matrix: the degenerate rank-deficient instance. -/
theorem compress_frame_swap_kernel :
    compress frameE0 swapUnitary frameE0 = (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i ; fin_cases j ;
    simp [compress, frameE0, swapUnitary, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- The non-degenerate concrete encoding. -/
theorem encoding_full : ProjectedUnitaryEncoding (1 : Matrix (Fin 1) (Fin 1) ℂ)
    swapUnitary frameE0 frameE1 :=
  ⟨swapUnitary_mem_unitary, isIsometry_frameE0, isIsometry_frameE1, compress_frame_swap⟩

/-- The degenerate (rank deficient) concrete encoding. -/
theorem encoding_kernel : ProjectedUnitaryEncoding (0 : Matrix (Fin 1) (Fin 1) ℂ)
    swapUnitary frameE0 frameE0 :=
  ⟨swapUnitary_mem_unitary, isIsometry_frameE0, isIsometry_frameE0, compress_frame_swap_kernel⟩

/-! ## The endpoint on the concrete encodings -/

/-- The endpoint `g40_endpoint` instantiates on the concrete non-degenerate
encoding: the same execution realises the source word, its measured CPP
ledger, the gap-free closed-sector transport and the threshold success
branch. -/
theorem regression_endpoint_full :
    ∃ (Pw : Polynomial ℝ) (J k : ℕ) (Φ : List ℝ),
      Φ.length = 2*J+1+2*3^k ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) =
        (2*J+1+2*3^k, 2*J+2*3^k, 2*J+2+2*3^k, 2*J+1+2*3^k) ∧
      ‖Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedRightSector (1 : Matrix (Fin 1) (Fin 1) ℂ) (1/2 : ℝ)
          * (oddSingularTransform (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (fun x : ℝ => ((Pw.eval x : ℝ) : ℂ)))ᴴ
          * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector (1 : Matrix (Fin 1) (Fin 1) ℂ) (1/2 : ℝ)
        - ((1/2 : ℝ) / 2 : ℂ) • (matrixPseudoinverse (1 : Matrix (Fin 1) (Fin 1) ℂ)
          * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector (1 : Matrix (Fin 1) (Fin 1) ℂ) (1/2 : ℝ))‖ ≤ 1/4 := by
  obtain ⟨Pw, J, k, Φ, hlen, _, _, _, _, _, _, hcounts, hsector, _⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_endpoint (H := Fin 2) (I := Fin 1) (O := Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℂ)
      swapUnitary frameE0 frameE1 (1/4 : ℝ) (1/2 : ℝ) encoding_full
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Pw, J, k, Φ, hlen, hcounts, hsector⟩

/-- The endpoint `g40_endpoint` also instantiates on the concrete degenerate
encoding: the same execution realises the word and the measured ledger for a
rank-deficient system, whose singular value is `0`. -/
theorem regression_endpoint_kernel :
    ∃ (Pw : Polynomial ℝ) (J k : ℕ) (Φ : List ℝ),
      Φ.length = 2*J+1+2*3^k ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) =
        (2*J+1+2*3^k, 2*J+2*3^k, 2*J+2+2*3^k, 2*J+1+2*3^k) ∧
      ‖Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedRightSector (0 : Matrix (Fin 1) (Fin 1) ℂ) (1/2 : ℝ)
          * (oddSingularTransform (0 : Matrix (Fin 1) (Fin 1) ℂ)
            (fun x : ℝ => ((Pw.eval x : ℝ) : ℂ)))ᴴ
          * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector (0 : Matrix (Fin 1) (Fin 1) ℂ) (1/2 : ℝ)
        - ((1/2 : ℝ) / 2 : ℂ) • (matrixPseudoinverse (0 : Matrix (Fin 1) (Fin 1) ℂ)
          * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector (0 : Matrix (Fin 1) (Fin 1) ℂ) (1/2 : ℝ))‖ ≤ 1/4 := by
  obtain ⟨Pw, J, k, Φ, hlen, _, _, _, _, _, _, hcounts, hsector, _⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_endpoint (H := Fin 2) (I := Fin 1) (O := Fin 1) (0 : Matrix (Fin 1) (Fin 1) ℂ)
      swapUnitary frameE0 frameE0 (1/4 : ℝ) (1/2 : ℝ) encoding_kernel
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Pw, J, k, Φ, hlen, hcounts, hsector⟩

/-! ## The readout program on concrete spectral data -/

/-- The nontrivial spectral list of the regression: kernel, open mid band,
threshold stratum, band above the threshold, and a repeated mid-band value. -/
def regressionSpectrum : List ℝ := [0, 1/4, 1/2, 3/4, 1, 1/4]

/-- The kernel stratum is reported for the zero singular value, and the closed
sector keeps it. -/
theorem regression_readout_kernel :
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X 0).stratum = .kernel ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X 0).coefficient = 1 ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X 0).residual = 0 := by
  have hnpos : ¬(0 < (0 : ℝ)) := by norm_num
  have hneg : ¬((0 : ℝ) < 0) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsStratum]
    rw [ite_eq_right hneg, ite_eq_right hnpos]
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout]
    exact Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_closedSectorCoefficient_eq_one_of (δ := 1/2) (x := 0) (by norm_num) (le_refl 0)
      (Or.inl rfl)
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsWindowResidual]
    rw [ite_eq_right hnpos, ite_eq_right hneg]
    simp

/-- The open mid band is reported and removed by the closed sector. -/
theorem regression_readout_midband :
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (1/4)).stratum = .midBand ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (1/4)).coefficient = 0 ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (1/4)).residual = 3/4 := by
  have hneg : ¬((1/4 : ℝ) < 0) := by norm_num
  have hpos : (0 : ℝ) < 1/4 := by norm_num
  have hlt : (1/4 : ℝ) < 1/2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsStratum]
    rw [ite_eq_right hneg, ite_eq_left hpos, ite_eq_left hlt]
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout]
    exact Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_closedSectorCoefficient_eq_zero_of_lt (δ := 1/2) (x := 1/4) hpos hlt
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsWindowResidual, Polynomial.eval_X]
    rw [ite_eq_left hpos]
    norm_num

/-- The threshold stratum `σ = δ` is reported and **kept** by the closed
sector, while the published strict sector removes it. -/
theorem regression_readout_threshold :
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (1/2)).stratum = .threshold ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (1/2)).coefficient = 1 ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (1/2)).residual = 0 := by
  have hneg : ¬((1/2 : ℝ) < 0) := by norm_num
  have hpos : (0 : ℝ) < 1/2 := by norm_num
  have hnlt : ¬((1/2 : ℝ) < 1/2) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsStratum]
    rw [ite_eq_right hneg, ite_eq_left hpos, ite_eq_right hnlt, ite_eq_right hnlt]
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout]
    exact Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_closedSectorCoefficient_eq_one_of (δ := 1/2) (x := 1/2) (by norm_num) hpos.le
      (Or.inr le_rfl)
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsWindowResidual, Polynomial.eval_X]
    rw [ite_eq_left hpos]
    norm_num

/-- The band above the threshold is reported and kept. -/
theorem regression_readout_above :
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (3/4)).stratum = .above ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (3/4)).coefficient = 1 ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (3/4)).residual = 5/12 := by
  have hneg : ¬((3/4 : ℝ) < 0) := by norm_num
  have hpos : (0 : ℝ) < 3/4 := by norm_num
  have hnlt : ¬((3/4 : ℝ) < 1/2) := by norm_num
  have hlt : (1/2 : ℝ) < 3/4 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsStratum]
    rw [ite_eq_right hneg, ite_eq_left hpos, ite_eq_right hnlt, ite_eq_left hlt]
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout]
    exact Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_closedSectorCoefficient_eq_one_of (δ := 1/2) (x := 3/4) (by norm_num) hpos.le
      (Or.inr hlt.le)
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsWindowResidual, Polynomial.eval_X]
    rw [ite_eq_left hpos]
    norm_num

/-- The singular value `1` is reported in the band above the threshold. -/
theorem regression_readout_one :
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X 1).stratum = .above ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X 1).coefficient = 1 ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X 1).residual = 3/4 := by
  have hneg : ¬((1 : ℝ) < 0) := by norm_num
  have hpos : (0 : ℝ) < 1 := by norm_num
  have hnlt : ¬((1 : ℝ) < 1/2) := by norm_num
  have hlt : (1/2 : ℝ) < 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsStratum]
    rw [ite_eq_right hneg, ite_eq_left hpos, ite_eq_right hnlt, ite_eq_left hlt]
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout]
    exact Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_closedSectorCoefficient_eq_one_of (δ := 1/2) (x := 1) (by norm_num) hpos.le
      (Or.inr hlt.le)
  · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsWindowResidual, Polynomial.eval_X]
    rw [ite_eq_left hpos]
    norm_num

/-- The degenerate empty input: the readout program returns no stratum and no
residual at all. -/
theorem regression_readout_empty :
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadouts (1/2 : ℝ) Polynomial.X [] = [] ∧
      Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsMaxResidual (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadouts (1/2 : ℝ) Polynomial.X []) = 0 := by
  constructor
  · rfl
  · rfl

/-- The degenerate all-kernel input: the readout program returns two kernel
readouts. -/
theorem regression_readout_all_kernel :
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadouts (1/2 : ℝ) Polynomial.X [0, 0] =
      [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X 0,
       Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X 0] := by
  rfl

/-- Every stratum of the all-kernel readout is the kernel. -/
theorem regression_readout_all_kernel_strata :
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadouts (1/2 : ℝ) Polynomial.X [0, 0]).map (fun r => r.stratum)
      = [.kernel, .kernel] := by
  rw [regression_readout_all_kernel]
  simp only [List.map_cons, List.map_nil]
  rw [regression_readout_kernel.1]

/-- The measured residual of the all-kernel readout vanishes. -/
theorem regression_readout_all_kernel_residual :
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsMaxResidual (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadouts (1/2 : ℝ) Polynomial.X [0, 0]) = 0 := by
  rw [regression_readout_all_kernel]
  simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsMaxResidual, regression_readout_kernel.2.2]
  norm_num

/-- The measured worst-case residual of the nontrivial spectral list, taken
over the whole list including the removed mid band. -/
theorem regression_readout_max :
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsMaxResidual (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadouts (1/2 : ℝ) Polynomial.X regressionSpectrum) = 3/4 := by
  rw [show Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadouts (1/2 : ℝ) Polynomial.X regressionSpectrum
      = [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X 0,
         Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (1/4),
         Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (1/2),
         Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (3/4),
         Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X 1,
         Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadout (1/2 : ℝ) Polynomial.X (1/4)] by rfl]
  simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsMaxResidual, regression_readout_kernel.2.2,
    regression_readout_midband.2.2, regression_readout_threshold.2.2,
    regression_readout_above.2.2, regression_readout_one.2.2]
  norm_num

/-- The readout program's own guarantee, consumed on a concrete window and a
concrete spectral list: every stratum that the closed sector keeps has a
measured residual at most the windowed approximation error. -/
theorem regression_closed_sector_bound :
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsMaxResidual (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSectorReadouts (1 : ℝ) Polynomial.X [0, 1]) ≤ 1 := by
  refine Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_qlsMaxResidual_le (δ := 1) (ε := 1) (by norm_num) (by norm_num)
    (by simp [Polynomial.eval_X]) ?_ ?_ ?_
  · intro x hx
    rw [Set.mem_Icc] at hx
    have hx1 : x = 1 := le_antisymm hx.2 hx.1
    rw [hx1]
    simp only [Polynomial.eval_X]
    norm_num
  · intro σ hσ
    simp only [List.mem_cons, List.mem_singleton] at hσ
    rcases hσ with rfl | rfl | h
    · constructor <;> norm_num
    · constructor <;> norm_num
    · simp at h
  · intro σ hσ
    simp only [List.mem_cons, List.mem_singleton] at hσ
    rcases hσ with rfl | rfl | h
    · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsStratum]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      simp
    · simp only [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsStratum]
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      simp
    · simp at h


/-- The threshold point of the closed band is consistent for every `ε ≥ 0`:
the consumer side of the removal of the `ε ≤ δ` condition, consumed on a
concrete window and a concrete threshold. -/
theorem regression_threshold_point :
    |Polynomial.X.eval (1 : ℝ) - 1/2| ≤ 1 := by
  refine Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_threshold_point_consistency (ε := 1) (δ := 1) (by norm_num) (by norm_num)
    (by norm_num) ?_
  intro x hx
  rw [Set.mem_Icc] at hx
  have hx1 : x = 1 := le_antisymm hx.2 hx.1
  rw [hx1]
  simp only [Polynomial.eval_X]
  norm_num

/-! ## The measured access ledger of the actual source word -/

/-- The measured ledger of the empty source word: nothing is called. -/
theorem regression_ledger_empty : Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSourceLedger ([] : List ℝ) = (0, 0, 0, 0) := by
  rfl

/-- The measured ledger of a one-phase source word. -/
theorem regression_ledger_single : Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSourceLedger ([0.3] : List ℝ) = (1, 0, 2, 1) := by
  rfl

/-- The measured ledger of a three-phase source word. -/
theorem regression_ledger_triple :
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSourceLedger ([0.3, 0.1, 0.7] : List ℝ) = (3, 2, 4, 3) := by
  rfl

/-- The measured ledger of the actual source word is the ledger reported by
the threshold readout report, i.e. the cost belongs to the same execution as
the read-out. -/
theorem regression_report_ledger :
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsThresholdReport (1/2 : ℝ) Polynomial.X regressionSpectrum ([0.3, 0.1, 0.7] : List ℝ)).ledger
      = (3, 2, 4, 3) ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsThresholdReport (1/2 : ℝ) Polynomial.X regressionSpectrum ([0.3, 0.1, 0.7] : List ℝ)).wordLength
        = 3 := by
  simp [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsThresholdReport, regression_ledger_triple]

-- The measured ledger values, as executed.
#eval Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSourceLedger ([] : List ℝ)
#eval Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSourceLedger ([0.3] : List ℝ)
#eval Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSourceLedger ([0.3, 0.1, 0.7] : List ℝ)


/-! ## The removal of the `ε ≤ δ` condition, consumed on concrete data -/

/-- The relaxed window family instantiates in the regime the published family
cannot be instantiated in — `ε = 1/2 > δ = 1/4` — and the window it produces
is a globally bounded odd polynomial that `ε`-approximates the `(δ/2)`-scaled
reciprocal on the closed band `[δ, 1]` and vanishes at the origin. -/
theorem regression_relaxed_window :
    ∃ (Pw : Polynomial ℝ) (J k : ℕ),
      (2*J+1 : ℝ) ≤ 32*(2/(1/4 : ℝ))*Real.log (16/((1/4 : ℝ)*(1/2 : ℝ))) ∧
      ((3 : ℝ)^k) ≤ 3*(64/((1/4 : ℝ)*(1/2 : ℝ)))^(12/((1/4 : ℝ)*(1/4 : ℝ))) ∧
      Pw.natDegree ≤ 2*J+1+2*3^k ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |Pw.eval x| ≤ 1) ∧
      Pw.eval 0 = 0 ∧
      (∀ x ∈ Set.Icc (1/4 : ℝ) 1, |Pw.eval x - ((1/4 : ℝ)/2)/x| ≤ 1/2) := by
  obtain ⟨Pw, J, k, hbudget, h3k, hdeg, _, hbound, heval0, happrox⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_relaxedWindowedReciprocal (1/2 : ℝ) (1/4 : ℝ) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ⟨Pw, J, k, hbudget, h3k, hdeg, hbound, heval0, happrox⟩

/-- The threshold point of the relaxed window: the actual window produced in
the `ε > δ` regime reaches the target value `(δ/2)/δ = 1/2` at the threshold
`x = δ` within the requested accuracy `ε`. -/
theorem regression_relaxed_threshold_point :
    ∃ (Pw : Polynomial ℝ) (J k : ℕ),
      Pw.natDegree ≤ 2*J+1+2*3^k ∧ |Pw.eval (1/4 : ℝ) - 1/2| ≤ 1/2 := by
  obtain ⟨Pw, J, k, _, _, hdeg, _, _, _, happrox⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_relaxedWindowedReciprocal (1/2 : ℝ) (1/4 : ℝ) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨Pw, J, k, hdeg, ?_⟩
  exact Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_threshold_point_consistency (ε := 1/2) (δ := 1/4) (by norm_num) (by norm_num)
    (by norm_num) happrox

/-- The endpoint without `ε ≤ δ` instantiates on the concrete non-degenerate
encoding in the regime `ε = 1/2 > δ = 1/4`: the same execution realises the
source word, its measured CPP access ledger and the gap-free closed-sector
corner transport at the requested accuracy `1/2`. -/
theorem regression_endpoint_relaxed_full :
    ∃ (Pw : Polynomial ℝ) (J k : ℕ) (Φ : List ℝ),
      Φ.length = 2*J+1+2*3^k ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) =
        (2*J+1+2*3^k, 2*J+2*3^k, 2*J+2+2*3^k, 2*J+1+2*3^k) ∧
      ‖Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedRightSector (1 : Matrix (Fin 1) (Fin 1) ℂ) (1/4 : ℝ)
          * (oddSingularTransform (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (fun x : ℝ => ((Pw.eval x : ℝ) : ℂ)))ᴴ
          * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector (1 : Matrix (Fin 1) (Fin 1) ℂ) (1/4 : ℝ)
        - ((1/4 : ℝ) / 2 : ℂ) • (matrixPseudoinverse (1 : Matrix (Fin 1) (Fin 1) ℂ)
          * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector (1 : Matrix (Fin 1) (Fin 1) ℂ) (1/4 : ℝ))‖ ≤ 1/2 := by
  obtain ⟨Pw, J, k, Φ, hlen, _, _, _, _, _, _, hcounts, hsector, _⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_endpoint_noEpsLeDelta (H := Fin 2) (I := Fin 1) (O := Fin 1)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) swapUnitary frameE0 frameE1 (1/2 : ℝ) (1/4 : ℝ)
      encoding_full (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Pw, J, k, Φ, hlen, hcounts, hsector⟩

/-- The endpoint without `ε ≤ δ` also instantiates on the concrete degenerate
(rank deficient) encoding in the same regime: the word and the measured ledger
exist for a system whose only singular value is `0`, and the closed-sector
transport still holds at the requested accuracy. -/
theorem regression_endpoint_relaxed_kernel :
    ∃ (Pw : Polynomial ℝ) (J k : ℕ) (Φ : List ℝ),
      Φ.length = 2*J+1+2*3^k ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) =
        (2*J+1+2*3^k, 2*J+2*3^k, 2*J+2+2*3^k, 2*J+1+2*3^k) ∧
      ‖Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedRightSector (0 : Matrix (Fin 1) (Fin 1) ℂ) (1/4 : ℝ)
          * (oddSingularTransform (0 : Matrix (Fin 1) (Fin 1) ℂ)
            (fun x : ℝ => ((Pw.eval x : ℝ) : ℂ)))ᴴ
          * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector (0 : Matrix (Fin 1) (Fin 1) ℂ) (1/4 : ℝ)
        - ((1/4 : ℝ) / 2 : ℂ) • (matrixPseudoinverse (0 : Matrix (Fin 1) (Fin 1) ℂ)
          * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector (0 : Matrix (Fin 1) (Fin 1) ℂ) (1/4 : ℝ))‖ ≤ 1/2 := by
  obtain ⟨Pw, J, k, Φ, hlen, _, _, _, _, _, _, hcounts, hsector, _⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_endpoint_noEpsLeDelta (H := Fin 2) (I := Fin 1) (O := Fin 1)
      (0 : Matrix (Fin 1) (Fin 1) ℂ) swapUnitary frameE0 frameE0 (1/2 : ℝ) (1/4 : ℝ)
      encoding_kernel (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Pw, J, k, Φ, hlen, hcounts, hsector⟩

/-- The threshold success branch of the endpoint without `ε ≤ δ`, consumed on
the concrete encoding: every vector in the closed threshold sector is solved by
the recovered solution with measured residual at most `ε = 1/2` times its
norm. -/
theorem regression_endpoint_relaxed_branch :
    ∃ (Pw : Polynomial ℝ) (J k : ℕ) (Φ : List ℝ),
      Φ.length = 2*J+1+2*3^k ∧
      (∀ b : Fin 1 → ℂ, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector (1 : Matrix (Fin 1) (Fin 1) ℂ) (1/4 : ℝ) *ᵥ b = b →
        Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsNormVec ((Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedRightSector (1 : Matrix (Fin 1) (Fin 1) ℂ) (1/4 : ℝ)
            * (oddSingularTransform (1 : Matrix (Fin 1) (Fin 1) ℂ)
              (fun x : ℝ => ((Pw.eval x : ℝ) : ℂ)))ᴴ) *ᵥ b
          - ((1/4 : ℝ) / 2 : ℂ) • (matrixPseudoinverse (1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ b))
        ≤ (1/2 : ℝ) * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsNormVec b) := by
  obtain ⟨Pw, J, k, Φ, hlen, _, _, _, _, _, _, _, _, hbranch⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_endpoint_noEpsLeDelta (H := Fin 2) (I := Fin 1) (O := Fin 1)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) swapUnitary frameE0 frameE1 (1/2 : ℝ) (1/4 : ℝ)
      encoding_full (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Pw, J, k, Φ, hlen, hbranch⟩


/-! ## A rectangular consumer instance -/

/-- The identity operator on the two-dimensional workspace. -/
def idWorkspace : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

/-- The identity is involutive, hence unitary. -/
theorem idWorkspace_mul_adjoint : idWorkspace * idWorkspaceᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [idWorkspace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- The identity lies in the unitary group. -/
theorem idWorkspace_mem_unitary : idWorkspace ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa only [Matrix.star_eq_conjTranspose] using idWorkspace_mul_adjoint

/-- The identity is an isometry. -/
theorem idWorkspace_isIsometry : IsIsometry idWorkspace := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [idWorkspace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- The rectangular `2 × 1` system matrix: one row, one column, one nonzero
entry — a rank-one system with more rows than columns. -/
def rectSystem : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i j => if i.val = 0 then (if j.val = 0 then 1 else 0) else 0

/-- The rectangular workspace frame onto the first basis vector. -/
def rectFrame : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i j => if i.val = 0 then (if j.val = 0 then 1 else 0) else 0

/-- The rectangular frame is an isometry. -/
theorem rectFrame_isIsometry : IsIsometry rectFrame := by
  ext i j
  fin_cases i ; fin_cases j ;
    simp [rectFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- The compression of the workspace identity between the identity output frame
and the rectangular input frame is the rectangular system matrix. -/
theorem compress_id_rectFrame : compress idWorkspace idWorkspace rectFrame = rectSystem := by
  have h : idWorkspaceᴴ * idWorkspace = 1 := idWorkspace_isIsometry
  simp [compress, Matrix.mul_assoc, h, rectSystem, rectFrame]

/-- The rectangular concrete encoding: a `2 × 1` system inside a
two-dimensional workspace. -/
theorem encoding_rectangular :
    ProjectedUnitaryEncoding rectSystem idWorkspace idWorkspace rectFrame :=
  ⟨idWorkspace_mem_unitary, idWorkspace_isIsometry, rectFrame_isIsometry,
    compress_id_rectFrame⟩

/-- The endpoint without `ε ≤ δ` instantiates on the **rectangular** concrete
encoding: the consumer of this package is a rectangular threshold system, and
the same execution realises the source word, its measured CPP access ledger
and the gap-free closed-sector corner transport in the regime
`ε = 1/2 > δ = 1/4`. -/
theorem regression_endpoint_relaxed_rectangular :
    ∃ (Pw : Polynomial ℝ) (J k : ℕ) (Φ : List ℝ),
      Φ.length = 2*J+1+2*3^k ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) =
        (2*J+1+2*3^k, 2*J+2*3^k, 2*J+2+2*3^k, 2*J+1+2*3^k) ∧
      ‖Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedRightSector rectSystem (1/4 : ℝ)
          * (oddSingularTransform rectSystem (fun x : ℝ => ((Pw.eval x : ℝ) : ℂ)))ᴴ
          * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector rectSystem (1/4 : ℝ)
        - ((1/4 : ℝ) / 2 : ℂ) • (matrixPseudoinverse rectSystem
          * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector rectSystem (1/4 : ℝ))‖ ≤ 1/2 := by
  obtain ⟨Pw, J, k, Φ, hlen, _, _, _, _, _, _, hcounts, hsector, _⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_endpoint_noEpsLeDelta (H := Fin 2) (I := Fin 1) (O := Fin 2)
      rectSystem idWorkspace idWorkspace rectFrame (1/2 : ℝ) (1/4 : ℝ)
      encoding_rectangular (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Pw, J, k, Φ, hlen, hcounts, hsector⟩

/-- The threshold success branch of the endpoint without `ε ≤ δ`, consumed on
the **rectangular** concrete encoding: a solution vector of the `2 × 1`
system is recovered with measured residual at most `ε = 1/2` times its norm. -/
theorem regression_endpoint_relaxed_rectangular_branch :
    ∃ (Pw : Polynomial ℝ) (J k : ℕ) (Φ : List ℝ),
      Φ.length = 2*J+1+2*3^k ∧
      (∀ b : Fin 2 → ℂ, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedLeftSector rectSystem (1/4 : ℝ) *ᵥ b = b →
        Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsNormVec ((Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.closedRightSector rectSystem (1/4 : ℝ)
            * (oddSingularTransform rectSystem
              (fun x : ℝ => ((Pw.eval x : ℝ) : ℂ)))ᴴ) *ᵥ b
          - ((1/4 : ℝ) / 2 : ℂ) • (matrixPseudoinverse rectSystem *ᵥ b))
        ≤ (1/2 : ℝ) * Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsNormVec b) := by
  obtain ⟨Pw, J, k, Φ, hlen, _, _, _, _, _, _, _, _, hbranch⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_endpoint_noEpsLeDelta (H := Fin 2) (I := Fin 1) (O := Fin 2)
      rectSystem idWorkspace idWorkspace rectFrame (1/2 : ℝ) (1/4 : ℝ)
      encoding_rectangular (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Pw, J, k, Φ, hlen, hbranch⟩

/-! ## The Corollary 8 bridge, consumed on concrete data -/

/-- The Corollary 8 bridge instantiates in the `ε > δ` regime: the *complex
completion* of the actual relaxed window is the primary response `P` of a
completed pair, it satisfies the four printed conditions of Corollary 8
indexed by **its own** degree, and the printed corollary delivers a word `Φ` of
exactly `P.natDegree` real angles whose full complex response is `P`.

The window budget is inherited: the word never costs more angles than the
printed degree budget `2J+1+2·3^k` of the relaxed window family. -/
theorem regression_cor8_bridge :
    ∃ (Pw : Polynomial ℝ) (P : Polynomial ℂ) (J k : ℕ) (Φ : List ℝ),
      Pw.natDegree ≤ 2*J+1+2*3^k ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |Pw.eval x| ≤ 1) ∧
      (∀ x : ℝ, (P.eval (x : ℂ)).re = Pw.eval x) ∧
      Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.QlsCor8Conditions P ∧
      P.natDegree ≤ 2*J+1+2*3^k ∧
      P.natDegree % 2 = 1 ∧
      Φ.length = P.natDegree ∧
      sourcePhaseResponse Φ = P ∧
      (∀ Ψ : List ℝ, sourcePhaseResponse Ψ = P →
        P.natDegree ≤ Ψ.length ∧ Ψ.length % 2 = P.natDegree % 2) := by
  obtain ⟨Pw, P, J, k, Φ, hdeg, hbound, hre, hfour, hPdeg, hPmod, hΦlen, hΦresp, hmin⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_cor8Bridge (1/2 : ℝ) (1/4 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Pw, P, J, k, Φ, hdeg, hbound, hre, hfour, hPdeg, hPmod, hΦlen, hΦresp, hmin⟩

/-- The four printed conditions of Corollary 8 hold on the concrete complex
response: the parity of its **own** degree, the contractive bound on the closed
signal interval, the expansive bound off the open signal interval, and the
imaginary-axis bound — which the printed corollary asks for at even degree
only, and which is therefore vacuous at this odd degree. -/
theorem regression_cor8_four_conditions :
    ∃ (P : Polynomial ℂ),
      Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.QlsCor8Conditions P ∧
      P.natDegree % 2 = 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, Complex.normSq (P.eval (Complex.ofReal x)) ≤ 1) ∧
      (∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 →
        1 ≤ Complex.normSq (P.eval (Complex.ofReal x))) ∧
      (P.natDegree % 2 = 0 →
        ∀ y : ℝ, 1 ≤ Complex.normSq (P.eval (Complex.ofReal y * Complex.I))) := by
  obtain ⟨_Pw, P, _J, _k, _Φ, _, _, _, hfour, _, hPmod, _, _, _⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_cor8Bridge (1/2 : ℝ) (1/4 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, hfour, hPmod, hfour.inner, hfour.outer, hfour.imaginary⟩

/-- The Corollary 8 word drives the realised odd singular transform: the word
delivered by the bridge has the *same* real part as the window, so the published
source-length bridge compiles it into the very same projected unitary encoding
of the realised odd singular transform, and the measured CPP access ledger is
the ledger of that word. -/
theorem regression_cor8_source_word :
    ∃ (Pw : Polynomial ℝ) (P : Polynomial ℂ) (J k : ℕ) (Φ : List ℝ),
      Φ.length = P.natDegree ∧
      P.natDegree ≤ 2*J+1+2*3^k ∧
      sourcePhaseResponse Φ = P ∧
      (∀ x : ℝ, (P.eval (x : ℂ)).re = Pw.eval x) ∧
      ProjectedUnitaryEncoding
        (oddSingularTransform (1 : Matrix (Fin 1) (Fin 1) ℂ)
          (fun x : ℝ => ((Pw.eval x : ℝ) : ℂ)))
        (sourceRealWord swapUnitary (rangeProjector frameE1) (rangeProjector frameE0) Φ)
        (sourceAverageClean frameE0) (sourceAverageClean frameE1) ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) =
        (Φ.length, 2*(Φ.length/2), 2*((Φ.length+1)/2), Φ.length) := by
  obtain ⟨Pw, P, J, k, Φ, hΦlen, hPdeg, hΦresp, hre, henc, hcounts⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_cor8_sourceWord (H := Fin 2) (I := Fin 1) (O := Fin 1)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) swapUnitary frameE0 frameE1 (1/2 : ℝ) (1/4 : ℝ)
      encoding_full (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Pw, P, J, k, Φ, hΦlen, hPdeg, hΦresp, hre, henc, hcounts⟩

/-- The measured report of the Corollary 8 word against its degree budget: the
word length, its odd parity branch, the measured access ledger of the compiled
CPP word, and the verdict that the word fits the nominal degree budget.

The ledger is the *measured* one — data calls, `P` accesses, `Q` accesses and
phase macros of the actual compiled word — and not a free field. -/
theorem regression_cor8_report :
    ∃ (P : Polynomial ℂ) (J k : ℕ) (Φ : List ℝ),
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report Φ (2*J+1+2*3^k)).wordLength = Φ.length ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report Φ (2*J+1+2*3^k)).parity = Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.QlsCor8Parity.odd ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report Φ (2*J+1+2*3^k)).ledger = Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsSourceLedger Φ ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report Φ (2*J+1+2*3^k)).budget = 2*J+1+2*3^k ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report Φ (2*J+1+2*3^k)).withinBudget = true ∧
      Φ.length = P.natDegree ∧
      P.natDegree ≤ 2*J+1+2*3^k := by
  obtain ⟨_Pw, P, J, k, Φ, _, _, _, _, hPdeg, hPmod, hΦlen, _, _⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_cor8Bridge (1/2 : ℝ) (1/4 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P, J, k, Φ, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · have hodd : Φ.length % 2 = 1 := hΦlen ▸ hPmod
    simp [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8ParityOf, Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.QlsCor8Parity, hodd]
  · rfl
  · rfl
  · have hle : Φ.length ≤ 2*J+1+2*3^k := hΦlen ▸ hPdeg
    simp [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report, hle]
  · exact hΦlen
  · exact hΦlen ▸ hPdeg

/-- The parity branch of the report is measured from the word length, and the
degenerate empty word is the even branch with an empty measured ledger. -/
theorem regression_cor8_parity_branch :
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8ParityOf 0 = Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.QlsCor8Parity.even ∧
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8ParityOf 1 = Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.QlsCor8Parity.odd ∧
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8ParityOf 4 = Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.QlsCor8Parity.even ∧
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report ([] : List ℝ) 0).ledger = (0, 0, 0, 0) ∧
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report ([] : List ℝ) 0).withinBudget = true ∧
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report ([] : List ℝ) 0).parity = Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.QlsCor8Parity.even := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

#eval Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report ([] : List ℝ) 0
#eval Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report ([0.3] : List ℝ) 1
#eval Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsCor8Report ([0.3, 0.1, 0.7] : List ℝ) 3

/-! ## The effective execution ledger, consumed on concrete data -/

/-- The measured execution ledger of a concrete three-phase source word on a
two-dimensional workspace: the access counts are the measured counts of the
compiled instruction word, the peak workspace is the workspace together with
the single ancilla flag, and the integer bit-time is the number of oracle
calls of that same word. -/
theorem regression_execution_ledger :
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsExecutionLedger ([0.3, 0.1, 0.7] : List ℝ) 2 =
      { wordLength := 3
        dataCalls := 3
        pAccesses := 2
        qAccesses := 4
        phaseMacros := 3
        peakWorkspace := 4
        bitTime := 6 } := by
  rfl

/-- The degenerate empty word has an empty ledger, and the peak workspace is
still the workspace plus the ancilla flag: the flag is allocated whether or not
the word calls anything. -/
theorem regression_execution_ledger_empty :
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsExecutionLedger ([] : List ℝ) 2 =
      { wordLength := 0
        dataCalls := 0
        pAccesses := 0
        qAccesses := 0
        phaseMacros := 0
        peakWorkspace := 4
        bitTime := 0 } := by
  rfl

/-- The integer bit-time of the concrete word is exactly twice its length, and
the same holds for the empty word. -/
theorem regression_execution_ledger_bitTime :
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsExecutionLedger ([0.3, 0.1, 0.7] : List ℝ) 2).bitTime = 6 ∧
    (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsExecutionLedger ([] : List ℝ) 2).bitTime = 0 := by
  constructor
  · rw [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_execution_ledger_bitTime]
    norm_num
  · rw [Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_execution_ledger_bitTime]
    norm_num

/-- The single-ancilla CΠNOT word of the concrete non-degenerate encoding is a
unitary on the label ⊗ flag ⊗ workspace space, and its measured access ledger
is the ledger of the very word that was compiled. -/
theorem regression_cpp_word_unitary :
    cppEvaluate swapUnitary (rangeProjector frameE1) (rangeProjector frameE0)
        (cppCompile (sourceRealFamily ([0.3, 0.1, 0.7] : List ℝ)))
      ∈ Matrix.unitaryGroup (Bool × (Bool × Fin 2)) ℂ ∧
    cppCounts (cppCompile (sourceRealFamily ([0.3, 0.1, 0.7] : List ℝ))) = (3, 2, 4, 3) := by
  obtain ⟨hu, hc⟩ := Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_cpp_word_unitary (H := Fin 2) (I := Fin 1) (O := Fin 1)
    (1 : Matrix (Fin 1) (Fin 1) ℂ) swapUnitary frameE0 frameE1 encoding_full
    ([0.3, 0.1, 0.7] : List ℝ)
  have hc' : cppCounts (cppCompile (sourceRealFamily ([0.3, 0.1, 0.7] : List ℝ))) = (3, 2, 4, 3) := by
    simpa [sourceRealFamily] using hc
  exact ⟨hu, hc'⟩

/-- The compiled CΠNOT word of the concrete encoding acts cleanly on the
prepared frame: the clean family embedding is mapped to the clean family
embedding times the phased alternating operator, so the ancilla flag carries
no garbage out of the execution. -/
theorem regression_cpp_word_clean :
    cppEvaluate swapUnitary (rangeProjector frameE1) (rangeProjector frameE0)
        (cppCompile (sourceRealFamily ([0.3, 0.1, 0.7] : List ℝ)))
      * cppFamilyClean (J := Bool) (H := Fin 2)
      = cppFamilyClean (J := Bool) (H := Fin 2)
        * select (J := Bool) (I := Fin 2)
          (fun j => phasedAlternating swapUnitary (rangeProjector frameE1)
            (rangeProjector frameE0) 1
            ((sourceRealFamily ([0.3, 0.1, 0.7] : List ℝ)).map
              (fun f => anglePhase (f j)))) := by
  exact Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_cpp_word_clean_action (H := Fin 2) (I := Fin 1) (O := Fin 1)
    (1 : Matrix (Fin 1) (Fin 1) ℂ) swapUnitary frameE0 frameE1 encoding_full
    ([0.3, 0.1, 0.7] : List ℝ)

/-- The endpoint's execution ledger is the ledger of the very word the endpoint
realises: its peak workspace is the two-dimensional workspace together with the
ancilla flag, its bit-time is bounded by the printed degree budget, and its
measured access counts are those of the compiled word. -/
theorem regression_endpoint_execution_ledger :
    ∃ (J k : ℕ) (Φ : List ℝ),
      Φ.length = 2*J+1+2*3^k ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsExecutionLedger Φ (Fintype.card (Fin 2))).peakWorkspace = 4 ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsExecutionLedger Φ (Fintype.card (Fin 2))).bitTime = 2*(2*J+1+2*3^k) ∧
      (Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsExecutionLedger Φ (Fintype.card (Fin 2))).wordLength = 2*J+1+2*3^k ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) =
        (2*J+1+2*3^k, 2*J+2*3^k, 2*J+2+2*3^k, 2*J+1+2*3^k) := by
  obtain ⟨_Pw, J, k, Φ, hlen, hword, _, _, hpeak, hbit, hcounts⟩ :=
    Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.clause40_endpoint_execution_ledger (H := Fin 2) (I := Fin 1) (O := Fin 1)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) swapUnitary frameE0 frameE1 (1/2 : ℝ) (1/4 : ℝ)
      encoding_full (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨J, k, Φ, hlen, hpeak, hbit, hword, hcounts⟩

#eval Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsExecutionLedger ([] : List ℝ) 2
#eval Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsExecutionLedger ([0.3] : List ℝ) 2
#eval Qatlib.Concepts.QsvtCore.LinearSystems.StageBQLSQSVT.qlsExecutionLedger ([0.3, 0.1, 0.7] : List ℝ) 2

end QsvtLinearSolve
end QatlibTests.QsvtLinearSolveRegression
/-! # Further consumers of the QSVT linear-system construction. -/

namespace QatlibTests.QsvtLinearSolveExecutionRegression

open Matrix

/-- The compiled access ledger of a QSVT word of length `d`. -/
example : ∀ d bitTime peakWorkspace : ℕ,
    (qlsQsvtAccessLedger d bitTime peakWorkspace).dataQueries = d ∧
      (qlsQsvtAccessLedger d bitTime peakWorkspace).phaseGates = d :=
  fun d bitTime peakWorkspace =>
    ⟨(clause17_access_ledger_counts d bitTime peakWorkspace).1,
      (clause17_access_ledger_counts d bitTime peakWorkspace).2.2.2⟩

/-- The concrete ledger at `d = 4`. -/
example : (qlsQsvtAccessLedger 4 0 0).dataQueries = 4 := by
  exact (clause17_access_ledger_counts 4 0 0).1

/-- The near-optimal degree budget of the source sign / rectangle route. -/
example : ∀ κ κ' : ℝ, ∀ ε ε' : ℝ, 0 ≤ κ → 0 ≤ κ' → 0 < ε → ε < 1 → 0 < ε' → ε' < 1 →
    κ ≤ κ' → Real.log (1 / ε) ≤ Real.log (1 / ε') →
      κ ^ 2 * Real.log (1 / ε) ≤ κ' ^ 2 * Real.log (1 / ε') :=
  clause17_near_optimal_degree_mono

/-! ## The near-optimal window counts, the stable
phase recovery, the single-ancilla realisation and the gate-level budget -/

/-- The near-optimal window count of the source route: the Eq. (17) length
budget and the Lemma 59 upper bound. -/
example : ∀ τ ε : ℝ, 0 ≤ τ → 0 < ε → ε ≤ 1 →
    τ + 1 ≤ (nearOptimalWindowCount τ ε : ℝ) ∧
      (nearOptimalWindowCount τ ε : ℝ) ≤
        11 * (τ + 1 + Real.log (32 / ε) /
          Real.log (1 + Real.log (32 / ε) / max τ 1)) :=
  fun τ ε hτ hε hε1 => clause17_near_optimal_window_count τ ε hτ hε hε1

/-- The efficient stable phase recovery is certified on every legal input. -/
example : ∀ (p : List ℚ) (d : ℕ) (eps : ℚ), PhaseInversionLegal p d eps →
    PhaseInversionCertified efficientInversion p d eps :=
  fun p d eps hleg => clause17_efficient_phase_recovery p d eps hleg

/-- The single-ancilla realisation of the source controlled primitive. -/
example : ∀ θ : ℝ,
    lcHad * Matrix.diagonal ![1, Complex.exp (Complex.I * (θ : ℂ))] * lcHad =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) • lcSignalStep θ :=
  clause17_single_ancilla_realization

/-- The effective frame and `PREPARE` of the source route, for an arbitrary
frame. -/
example : ∀ {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (L : Matrix W I ℂ) (ψ : I → ℂ),
    lcPlusFrame L *ᵥ ψ = lcBranchVector (fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) (L *ᵥ ψ) :=
  by
    intro I W _ _ _ _ L ψ
    exact clause17_effective_frame_prepare L ψ

/-- The controlled walk acts on the ancilla branch by the diagonal `diag(1, z)`. -/
example : ∀ {W : Type} [Fintype W] [DecidableEq W]
    (V : Matrix W W ℂ) (w : W → ℂ) (z : ℂ) (_hw : V *ᵥ w = z • w) (a : Fin 2 → ℂ),
    lcControlledWalk V *ᵥ lcBranchVector a w =
      lcBranchVector ((Matrix.diagonal ![1, z]) *ᵥ a) w :=
  by
    intro W _ _ V w z _hw a
    exact clause17_controlled_walk_branch V w z _hw a

/-- The finite-bit, peak-space and integer bit-time budget of a legal
gate-level program. -/
example : ∀ (P : GateLevelSimulation), SimulationLegal P →
    baseGateCost P ≤ P.bitTime ∧ P.successWire < P.qubitCount :=
  fun P h => clause17_gate_level_budget P h

/-- The program budget record agrees with the published gate-level model. -/
example : ∀ (P : GateLevelSimulation) (classicalBits : ℕ), SimulationLegal P →
    (qlsQsvtProgramBudget P classicalBits).gateCount = baseGateCost P ∧
      (qlsQsvtProgramBudget P classicalBits).gateCount ≤
        (qlsQsvtProgramBudget P classicalBits).bitTime ∧
      (qlsQsvtProgramBudget P classicalBits).qubits = P.qubitCount :=
  fun P classicalBits h => clause17_program_budget_consistent P classicalBits h

/-! The whole endpoint of the construction is axiom-clean. -/
#print axioms clause17_endpoint
#print axioms clause17_near_optimal_window_count
#print axioms clause17_efficient_phase_recovery
#print axioms clause17_single_ancilla_realization
#print axioms clause17_effective_frame_prepare
#print axioms clause17_controlled_walk_branch
#print axioms clause17_gate_level_budget
#print axioms clause17_program_budget_consistent

end QatlibTests.QsvtLinearSolveExecutionRegression
