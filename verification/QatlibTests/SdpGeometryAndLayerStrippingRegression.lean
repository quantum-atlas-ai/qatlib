/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.NormNum.RealSqrt
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation
public import Qatlib.Concepts.MonteCarloMean.PayoffRotation.LayerStrippingCertifiedStability
public import Qatlib.Concepts.SdpDuality.ConeSeparation.SharedMatrixOptimization

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.SdpDuality.ConeSeparation
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G7
open Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G8
open Qatlib.Concepts.SdpDuality.ConeSeparation.SdpDuality
open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation
open Qatlib.Concepts.MonteCarloMean.PayoffRotation Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.FiniteLocc.LOCCProgram.LayerStrippingCertifiedStability
open Qatlib.Concepts.FiniteLocc.LOCCProgram.LayerStrippingCertifiedStability.CertLayerStrip

/-!
# Strict consumer for the matrix-computation construction

This is the strict regression for the matrix-computation construction.  It exercises
the published endpoints on *concrete* finite inputs:

* a one-dimensional computable real and a one-dimensional computable Hermitian
  matrix, used for the reliable quantisation of general real / complex
  inputs;
* a two-dimensional computable Hermitian matrix with a non-trivial spectral
  gap, used for the rounding's effect on the spectral gap, the Gram error, the
  same-word output and the conditional margin;
* the degenerate all-zero matrix, used for the zero branch of the rounding;
* a finite data description of a near-isometry with a certified defect, used
  for the fixed finite gate table, the gate / ancilla / bit-time counts, the
  operator error and the success budget.

Every statement below is a *consumer* of the construction theorems: it reuses
the published FQNs and checks the concrete behaviour, it does not restate the
construction.
-/

namespace Qatlib.MatrixComputationNextRegression

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder

set_option autoImplicit false

/-! ## §1 Concrete inputs -/

/-- The one-dimensional computable real: the constant `1`, read exactly at
every precision. -/
def sampleReal : CauchyReal where
  approx := fun _ => 1
  cauchy := by
    intro p q
    show (↑|(1 : ℚ) - 1| : ℝ) ≤ ratUnitR p + ratUnitR q
    have h0 : |(1 : ℚ) - 1| = 0 := by norm_num
    rw [h0]
    have hpos : (0 : ℝ) < ratUnitR p + ratUnitR q := by
      unfold ratUnitR
      positivity
    have hcast : ((0 : ℚ) : ℝ) = 0 := by norm_num
    rw [hcast]
    exact le_of_lt hpos

/-- The one-dimensional computable Hermitian matrix: the constant `1`, read
exactly at every precision. -/
def sampleMatrix : CauchyComplexMatrix (Fin 1) :=
  CauchyComplexMatrix.ofRational (fun _ _ => 1)

/-- The two-dimensional computable Hermitian matrix with a non-trivial
spectral gap: the diagonal matrix with entries `2` and `1`. -/
def sampleGap : CauchyComplexMatrix (Fin 2) :=
  CauchyComplexMatrix.ofRational
    (fun i j => if i = j then (if i = 0 then 2 else 1) else 0)

/-- The degenerate computable Hermitian matrix: the zero matrix, read exactly
at every precision. -/
def sampleZero : CauchyComplexMatrix (Fin 1) :=
  CauchyComplexMatrix.ofRational (fun _ _ => 0)

/-- A finite data description of a near-isometry: the two-coordinate identity
frame, with a certified defect of zero and three data entries. -/
def sampleFrame : FrameData 2 where
  gram := fun i j => if i = j then 1 else 0
  defect := 0
  entries := 3
  defect_nonneg := by norm_num

/-! ## §2 The reliable quantisation on concrete inputs -/

/-- **The finite digits on a concrete computable real.**  Reading
`digitsFor 3` bits of the constant `1` certifies an error at most `2^{-3}`,
and the representation records the value, the error and the bit count
separately. -/
theorem sample_digits :
    (quantise sampleReal (digitsFor 3)).error ≤ ratUnitR 3 ∧
    (quantise sampleReal (digitsFor 3)).bits = digitsFor 3 ∧
    (quantise sampleReal (digitsFor 3)).value = 1 := by
  have h := Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.tunableGoal_digits sampleReal 3
  refine ⟨h.1, h.2.1, ?_⟩
  simp [quantise, sampleReal, digitsFor]

/-- **The entrywise rounding error on the concrete matrix.**  Every entry
of the quantised one-dimensional matrix differs from the actual entry by at
most `2^{-p}`, and the Frobenius and operator norms of the rounding error are
at most `card(I) · 2^{-p}`. -/
theorem sample_rounding :
    (∀ (p : ℕ) (i j : Fin 1),
      ‖quantiseMatrix sampleMatrix p i j - sampleMatrix.data i j‖ ≤ ratUnitR p) ∧
    (∀ (p : ℕ),
      spectralFrobenius (quantiseMatrix sampleMatrix p - sampleMatrix.data)
        ≤ (Fintype.card (Fin 1) : ℝ) * ratUnitR p) ∧
    (∀ (p : ℕ),
      ‖quantiseMatrix sampleMatrix p - sampleMatrix.data‖
        ≤ (Fintype.card (Fin 1) : ℝ) * ratUnitR p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p i j
    exact Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.tunableGoal_entry_error sampleMatrix p i j
  · intro p
    exact Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.tunableGoal_frobenius_error sampleMatrix p
  · intro p
    exact Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.tunableGoal_operator_error sampleMatrix p

/-- **The zero branch of the rounding.**  The degenerate zero matrix is
read exactly as well, so the rounding pays nothing on it. -/
theorem sample_zero :
    (∀ (p : ℕ) (i j : Fin 1),
      ‖quantiseMatrix sampleZero p i j - sampleZero.data i j‖ ≤ ratUnitR p) ∧
    (∀ (p : ℕ),
      ‖quantiseMatrix sampleZero p - sampleZero.data‖
        ≤ (Fintype.card (Fin 1) : ℝ) * ratUnitR p) := by
  refine ⟨?_, ?_⟩
  · intro p i j
    exact Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.tunableGoal_entry_error sampleZero p i j
  · intro p
    exact Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.tunableGoal_operator_error sampleZero p

/-- **The spectral gap of the concrete matrix is preserved by the
rounding.**  The ordered eigenvalue difference of the two-dimensional matrix is
bounded by `card(I) · 2^{-p}`, the gap between the two positions changes by at
most `2 card(I) · 2^{-p}`, and a gap larger than that stays positive — so the
same filter word remains valid for the quantised matrix. -/
theorem sample_gap :
    (∀ (p : ℕ) (hA : sampleGap.data.IsHermitian)
      (hÃ : (sym (quantiseMatrix sampleGap p)).IsHermitian)
      (i j : Fin (Fintype.card (Fin 2))),
      (orderedHermitianValues hA i - orderedHermitianValues hA j)
        - (orderedHermitianValues hÃ i - orderedHermitianValues hÃ j)
          ≤ 2 * (Fintype.card (Fin 2) : ℝ) * ratUnitR p) ∧
    (∀ (p : ℕ) (hA : sampleGap.data.IsHermitian)
      (hÃ : (sym (quantiseMatrix sampleGap p)).IsHermitian)
      (i j : Fin (Fintype.card (Fin 2))),
      2 * (Fintype.card (Fin 2) : ℝ) * ratUnitR p
        < orderedHermitianValues hA i - orderedHermitianValues hA j →
        0 < orderedHermitianValues hÃ i - orderedHermitianValues hÃ j ∧
        (orderedHermitianValues hA i - orderedHermitianValues hA j)
          - (orderedHermitianValues hÃ i - orderedHermitianValues hÃ j)
            ≤ 2 * (Fintype.card (Fin 2) : ℝ) * ratUnitR p) := by
  refine ⟨?_, ?_⟩
  · intro p hA hÃ i j
    exact Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.tunableGoal_spectral_gap sampleGap p hA hÃ i j
  · intro p hA hÃ i j hgap
    exact Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.tunableGoal_same_word_margin sampleGap p hA hÃ i j hgap

/-- **The Gram error of the concrete rounding.**  The sum of the squared
differences of the ordered eigenvalues is at most the squared Frobenius error
of the rounding. -/
theorem sample_gram :
    ∀ (p : ℕ) (hA : sampleGap.data.IsHermitian)
      (hÃ : (sym (quantiseMatrix sampleGap p)).IsHermitian),
      (∑ i : Fin (Fintype.card (Fin 2)),
        (orderedHermitianValues hA i - orderedHermitianValues hÃ i) ^ 2)
        ≤ ((Fintype.card (Fin 2) : ℝ) * ratUnitR p) ^ 2 :=
  fun p hA hÃ => Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.tunableGoal_gram_error sampleGap p hA hÃ

/-- **The reading cost of the concrete quantisation.**  Reading the
one-dimensional matrix at precision `4` costs `1 · 1 · 4 = 4` classical bits. -/
theorem sample_read_cost :
    matrixReadBits 1 4 = 1 * 1 * 4 ∧ matrixReadBits 1 4 ≤ 1 * 1 * (4 + 1) :=
  Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.tunableGoal_read_cost 1 4

/-! ## §3 The frame backend on a concrete description -/

/-- **The compiled PREPARE word of the concrete frame.**  The word has
`entries + 5 = 8` gates, occupies `entries + 1 = 4` ancilla registers, and
spends `entries + entries² = 12` classical integer bit-time. -/
theorem sample_frame :
    sampleFrame.prepareWord.length = 8 ∧
    sampleFrame.ancillas = 4 ∧
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.FrameData.totalBitTime sampleFrame = 3 + 3 * 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.optGoal_gate_count sampleFrame]
    simp [sampleFrame]
  · rw [Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.optGoal_ancillas sampleFrame]
    simp [sampleFrame]
  · rw [Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.optGoal_read_bit_time sampleFrame]
    simp [sampleFrame]

/-- **The fixed gate table of the concrete frame.**  Every gate of the
compiled word is one of the five fixed primitives. -/
theorem sample_fixed_gates :
    ∀ g ∈ sampleFrame.prepareWord, g ∈ FrameGateSet.all :=
  Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.optGoal_fixed_gate_table sampleFrame

/-- **The success budget of the concrete frame.**  The certified defect
of the sample description is zero, so the compiled word spends a success
budget of zero. -/
theorem sample_success_budget :
    0 ≤ (sampleFrame.defect : ℝ) ∧ 0 ≤ sampleFrame.defect ∧
    (sampleFrame.defect : ℝ) = 0 := by
  have h := Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.optGoal_success_budget sampleFrame
  refine ⟨h.1, h.2, ?_⟩
  simp [sampleFrame]

/-- **The implementability decision on the concrete frame.**  The sample
description fits both budgets, so the backend compiles it; a description whose
defect exceeds the error budget is refused instead. -/
theorem sample_implementability :
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.FrameData.implementable sampleFrame 0 12 ∧
    ¬ Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.FrameData.implementable sampleFrame (-1) 12 := by
  constructor
  · rw [Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.optGoal_implementability sampleFrame 0 12]
    refine ⟨?_, ?_⟩
    · simp [sampleFrame]
    · simp [sampleFrame, FrameData.totalBitTime, FrameData.readBitTime,
        FrameData.polarCorrectionBitTime]
  · intro h
    have h' := (Qatlib.Concepts.SpectralSketch.SpectrumPerturb.MatrixComputation.optGoal_implementability sampleFrame (-1) 12).mp h
    have h'' : (0 : ℝ) ≤ -1 := by simpa [sampleFrame] using h'.1
    linarith

end Qatlib.MatrixComputationNextRegression


/-! # Strict consumers for the certified layer-stripping stability run. -/

namespace QatlibTests.MatrixLayerStrippingStabilityRegression

set_option autoImplicit false
set_option maxHeartbeats 800000


/-- **The zero-step finite rational run.**  On any pair of
Gaussian-rational coefficient tables and any step error `η > 0` the certified
run of zero steps exists and is charged nothing. -/
theorem certified_layer_strip_zero_steps (η : ℝ) (hη : 0 < η) (a0 b0 : List GaussianRat) :
    ∃ r : CertLayerStrip η 0 (ratPoly a0) (ratPoly b0),
      r.certSteps = 0 ∧ r.certOps = 0 := by
  obtain ⟨r, hsteps, hops⟩ := exists_zero_threshold_layer_strip_certificate η hη a0 b0 0
  exact ⟨r, hsteps, by rw [hops]; norm_num⟩

/-- **The one-step finite rational run.**  On the empty
initial tables the certified run of one step exists, has exactly one step and
is charged the account `4 * 1 ^ 2 + 12 * 1 = 16`. -/
theorem certified_layer_strip_one_step (η : ℝ) (hη : 0 < η) :
    ∃ r : CertLayerStrip η 0 (ratPoly []) (ratPoly []),
      r.certSteps = 1 ∧ r.certOps = 16 := by
  obtain ⟨r, hsteps, hops⟩ := exists_zero_threshold_layer_strip_certificate η hη [] [] 1
  exact ⟨r, hsteps, by rw [hops]; norm_num⟩

/-- **A two-step finite rational run on concrete tables.**
Starting from the unit table `a0 = [(1, 0)]` and the zero table
`b0 = [(0, 0)]`, the certified run of two steps exists and is charged exactly
`4 * 2 ^ 2 + 12 * 2 = 40` operations. -/
theorem certified_layer_strip_two_steps (η : ℝ) (hη : 0 < η) :
    ∃ r : CertLayerStrip η 0 (ratPoly [(1, 0)]) (ratPoly [(0, 0)]),
      r.certSteps = 2 ∧ r.certOps = 40 := by
  obtain ⟨r, hsteps, hops⟩ := exists_zero_threshold_layer_strip_certificate η hη [(1, 0)] [(0, 0)] 2
  exact ⟨r, hsteps, by rw [hops]; norm_num⟩

/-- The unit table realises the unit constant polynomial, so the concrete
tables above are genuine finite-rational data. -/
theorem reg_ratPoly_unit : (ratPoly [(1, 0)]).coeff 0 = 1 := by
  rw [ratPoly_coeff]
  simp [gaussianRatComplex]

/-! ## Concrete non-degenerate divisor certificates -/

/-- The unit head table has head norm one, so the concrete budget
`γc + n·η = 1/2 + 2·(1/8) = 3/4` fits strictly. -/
theorem head_norm_fits_divisor_budget :
    (1 / 2 : ℝ) + 2 * (1 / 8 : ℝ) ≤ ‖(ratPoly [(1, 0)]).coeff 0‖ := by
  rw [reg_ratPoly_unit]
  norm_num

/-- **A concrete non-degenerate finite rational run.**
With the explicit divisor certificate `γc = 1/2`, the step error `η = 1/8`
and `n = 2` steps, the budget premise holds on the unit head table, so a
certified run carrying the non-degenerate certificate exists, runs exactly
two steps and is charged `40` operations. -/
theorem nondegenerate_layer_strip_two_steps :
    ∃ r : CertLayerStrip (1 / 8 : ℝ) (1 / 2 : ℝ) (ratPoly [(1, 0)]) (ratPoly [(0, 0)]),
      r.certSteps = 2 ∧ r.certOps = 40 := by
  obtain ⟨r, hsteps, hops⟩ :=
    exists_layer_strip_certificate_of_coefficient_margin (1 / 8 : ℝ) (by norm_num) 2 (1 / 2 : ℝ) [(1, 0)] [(0, 0)]
      (by norm_num) head_norm_fits_divisor_budget
  exact ⟨r, hsteps, by rw [hops]; norm_num⟩

/-- **The existence form on the same tables.**
The head norm `1` strictly exceeds `n·η = 1/4`, so a positive divisor
certificate is available without choosing it by hand. -/
theorem layer_strip_two_steps_of_head_norm :
    ∃ γc : ℝ, 0 < γc ∧ ∃ r : CertLayerStrip (1 / 8 : ℝ) γc
        (ratPoly [(1, 0)]) (ratPoly [(0, 0)]),
      r.certSteps = 2 ∧ r.certOps = 40 := by
  have hhead : 2 * (1 / 8 : ℝ)
      < ‖gaussianRatComplex (([(1, 0)] : List GaussianRat).getD 0 0)‖ := by
    simp [gaussianRatComplex]
    norm_num
  obtain ⟨γc, hγc, r, hsteps, hops⟩ :=
    exists_positive_threshold_layer_strip_certificate_of_head_margin (1 / 8 : ℝ) (by norm_num) 2 [(1, 0)] [(0, 0)] hhead
  exact ⟨γc, hγc, r, hsteps, by rw [hops]; norm_num⟩

/-! The certified layer-stripping consumption is axiom-clean and uses only the
project whitelist. -/
#print axioms certified_layer_strip_zero_steps
#print axioms certified_layer_strip_one_step
#print axioms certified_layer_strip_two_steps
#print axioms nondegenerate_layer_strip_two_steps
#print axioms layer_strip_two_steps_of_head_norm
#print axioms exists_zero_threshold_layer_strip_certificate

end QatlibTests.MatrixLayerStrippingStabilityRegression

namespace QatlibTests.SdpGeometry
open scoped InnerProductSpace ComplexOrder
noncomputable section

example : FinitePsdGeometry ℝ ∧ FinitePsdGeometry ℂ := ⟨psd_farkas_geometry_and_nonclosed_corner_image.1,psd_farkas_geometry_and_nonclosed_corner_image.2.1⟩

example (A : HermitianMat (Fin 0) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0))
    (b : EuclideanSpace ℝ (Fin 0)) : ApproxFeasible A b := by
  intro ε hε
  refine ⟨0,le_rfl,?_⟩
  have he : A 0 = b := Subsingleton.elim _ _
  simpa only [he, sub_self, norm_zero] using hε

example (A : HermitianMat (Fin 3) ℂ →L[ℝ] EuclideanSpace ℝ (Fin 0))
    (b : EuclideanSpace ℝ (Fin 0)) :
    (∀ y, 0 ≤ A.adjoint y → 0 ≤ ⟪b,y⟫_ℝ) ∧
    ¬ ∃ y, 0 ≤ A.adjoint y ∧ ⟪b,y⟫_ℝ < 0 := by
  have hp : ApproxFeasible A b := by
    intro ε hε
    refine ⟨0,le_rfl,?_⟩
    have he : A 0 = b := Subsingleton.elim _ _
    simpa only [he,sub_self,norm_zero] using hε
  exact ⟨(approximate_farkas A b).mp hp,
    fun h => (strict_separator_iff_not_approximate A b).mp h hp⟩

def badTarget : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => -1)
def separator : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)

/-- A strictly infeasible instance for the empty matrix space: the explicit
PSD-adjoint certificate `y = 1`. -/
theorem negative_target_separator :
    ∃ y : EuclideanSpace ℝ (Fin 1),
      0 ≤ (0 : HermitianMat (Fin 0) ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1)).adjoint y ∧
        ⟪badTarget,y⟫_ℝ < 0 := by
  refine ⟨separator,by simp,?_⟩
  norm_num [badTarget,separator,PiLp.inner_apply,Fin.sum_univ_one]

example : ¬ ApproxFeasible (0 : HermitianMat (Fin 0) ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1)) badTarget :=
  (strict_separator_iff_not_approximate _ _).mp negative_target_separator

/-- A weakly infeasible concrete complex Hermitian input, with its two
constraint coordinates fixed at `(0, 1)`. -/
example : (¬ ∃ X : HermitianMat (Fin 2) ℂ, 0 ≤ X ∧ cornerMap X = cornerTarget) ∧
    ApproxFeasible cornerMap cornerTarget ∧
    ¬ ∃ y, 0 ≤ cornerMap.adjoint y ∧ ⟪cornerTarget,y⟫_ℝ < 0 :=
  ⟨corner_infeasible,corner_approximately_feasible,corner_no_strict_separator⟩

def weakMatrix : HermitianMat (Fin 2) ℂ :=
  ⟨!![1/4,1;1,4], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]⟩

theorem weakMatrix_psd : 0 ≤ weakMatrix := by
  let v : Fin 2 → ℂ := ![1/2,2]
  have hp := Matrix.posSemidef_vecMulVec_self_star v
  apply HermitianMat.zero_le_iff.mpr
  change (!![1/4,1;1,4] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef
  convert hp using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [weakMatrix,v,Matrix.vecMulVec_apply]

/-- The real matrix `[[ε, 1], [1, 1/ε]]` at `ε = 1/4`, whose constraint
residual is exactly `ε`. -/
example : ‖cornerMap weakMatrix-cornerTarget‖ = 1/4 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖(1/4 : ℂ).re-0‖^2+‖(1 : ℂ).re-1‖^2) = 1/4
  norm_num

example : ∃ X : HermitianMat (Fin 2) ℂ, 0 ≤ X ∧ ‖cornerMap X-cornerTarget‖ = 1/100 :=
  corner_residual_family (1/100) (by norm_num)

example : ¬ IsClosed (cornerMap '' {X : HermitianMat (Fin 2) ℂ | 0 ≤ X}) := corner_image_not_closed

/-- The strict certificate pays a norm, giving a genuine residual lower bound
rather than merely reporting infeasibility. -/
example (X : HermitianMat (Fin 0) ℂ) (hX : 0 ≤ X) :
    1 ≤ ‖(0 : HermitianMat (Fin 0) ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1)) X-badTarget‖ := by
  have h := separator_residual_lower_bound
    (0 : HermitianMat (Fin 0) ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1)) badTarget separator (by simp) X hX
  norm_num [badTarget,separator,PiLp.inner_apply,EuclideanSpace.norm_eq,Fin.sum_univ_one] at h ⊢

end
end QatlibTests.SdpGeometry
