/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QsvtCore.QsVtMain.ConventionBridge
public import Qatlib.Concepts.CopyEvolution.Discriminate.ParallelQSVT
public import Qatlib.Concepts.QsvtCore.QsVtMain.CPPPhaseCompiler
public import Qatlib.Foundations.OperatorErrors.OperatorError
public import Qatlib.Concepts.QsvtLinearSolve.Angles.QlsQsvt

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QsvtLinearSolve.AnglesCore
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.BlockEncoding.BlockEncoding
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge

/-!
# Strict terminal-base absorption consumers for the QSVT linear-solver construction

Concrete-instance consumers of the word-level absorption layer of
`Qatlib.Concepts.QsvtLinearSolve.Angles.QlsQsvt`.

The main instance runs on one two-level workspace (`H = Bool`): a split
projector `devQ`, a non-unitary diagonal data oracle `devU`, the nontrivial
terminal base `b = -1`, the original first angle `φ = 0` and tail `[π / 2]`.
The absorbed table starts with the real angle `absorbedAngle (-1) 0` whose
phase is exactly `-1`; both words are evaluated entrywise to explicit
diagonals, the response polynomials to explicit coefficients, and the range
action reduces to the scalar `-1`. The charged ledgers of the compiled
base-one absorbed word, the compiled base-`b` original, and two CPP tables
coincide.

A second instance keeps the non-real base `Complex.I` to record why the
word-level normal form is a projector phase and not a global scalar: on this
split workspace the terminal base itself already acts as the conjugate phase
on one level.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Qatlib.Tests.QsvtLinearSolvePhaseResponseRegression

open Matrix Polynomial

section Instance

/-- The split projector onto the `false` level of the workspace. -/
private def devQ : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then (if b then (0 : ℂ) else 1) else 0

/-- A non-unitary diagonal data oracle: the word identity needs no unitarity. -/
private def devU : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then (if b then (2 : ℂ) else 3) else 0

private theorem devQ_apply (a b : Bool) :
    devQ a b = if a = b then (if b then (0 : ℂ) else 1) else 0 := rfl

private theorem devU_apply (a b : Bool) :
    devU a b = if a = b then (if b then (2 : ℂ) else 3) else 0 := rfl

private theorem devU_conjTranspose : devUᴴ = devU := by
  ext a b
  simp only [Matrix.conjTranspose_apply, devU_apply]
  cases a <;> cases b <;> simp

private theorem devQ_projector : IsOrthogonalProjector devQ := by
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, devQ_apply]
    cases a <;> cases b <;> simp
  · ext a b
    simp only [Matrix.star_apply, devQ_apply]
    cases a <;> cases b <;> simp

private theorem devNeg_isPhase : IsPhase (-1 : ℂ) := by
  unfold IsPhase
  norm_num

private theorem devI_isPhase : IsPhase Complex.I := by
  unfold IsPhase
  norm_num [Complex.star_def, Complex.I_mul_I]

private theorem dev_star_I : star Complex.I = -Complex.I := by
  norm_num [Complex.star_def]

private theorem anglePhase_zero_eq : anglePhase 0 = 1 := by
  show Complex.mk (Real.cos 0) (Real.sin 0) = 1
  rw [Real.cos_zero, Real.sin_zero]
  rfl

private theorem anglePhase_half_pi : anglePhase (Real.pi / 2) = Complex.I := by
  show Complex.mk (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2)) = Complex.I
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rfl

private theorem anglePhase_pi_eq : anglePhase Real.pi = -1 := by
  show Complex.mk (Real.cos Real.pi) (Real.sin Real.pi) = -1
  rw [Real.cos_pi, Real.sin_pi]
  apply Complex.ext <;> norm_num

/-- The absorbed first angle for base `-1` and original angle `0` is a real
representative of the phase `-1`. -/
theorem dev_absorbedAngle_phase : anglePhase (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle (-1 : ℂ) 0) = -1 := by
  rw [Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle_phase (-1 : ℂ) devNeg_isPhase 0, anglePhase_zero_eq, mul_one]

/-- Entrywise value of the controlled phase on the split workspace. -/
private theorem phaseRotation_devQ (z : ℂ) :
    phaseRotation devQ z = Matrix.diagonal (fun c => if c then star z else z) := by
  ext a b
  simp only [phaseRotation, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, devQ_apply, Matrix.diagonal_apply]
  cases a <;> cases b <;> simp

/-- The original (base-one, first angle `0`) word, computed entrywise to the
explicit diagonal `diag(9I, -4I)`. -/
private theorem dev_original_word :
    sourceDefWord devU devQ devQ (0 :: [Real.pi / 2]) =
      Matrix.diagonal (fun c : Bool => if c then (-4 * Complex.I : ℂ) else 9 * Complex.I) := by
  simp only [sourceDefWord, anglePhase_zero_eq, phaseRotation_one, one_mul,
    anglePhase_half_pi, phaseRotation_devQ, devU_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply, devU_apply, Matrix.diagonal_apply, dev_star_I]
  cases a <;> cases b <;> simp <;> ring

/-- The absorbed word, computed entrywise: the explicit diagonal
`diag(-9I, 4I)`. -/
private theorem dev_absorbed_word :
    sourceDefWord devU devQ devQ (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle (-1 : ℂ) 0 :: [Real.pi / 2]) =
      Matrix.diagonal (fun c : Bool => if c then (4 * Complex.I : ℂ) else -9 * Complex.I) := by
  rw [Qatlib.Concepts.QsvtLinearSolve.AnglesCore.sourceDefWord_absorb_terminal_base devU devQ devQ devQ_projector (-1 : ℂ)
    devNeg_isPhase 0 [Real.pi / 2], phaseRotation_devQ, star_neg, star_one,
    dev_original_word]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  cases a <;> cases b <;> simp

/-- The general theorem's two sides agree on the instance: the leading phase
applied to the original word reproduces the absorbed word. -/
private theorem dev_absorbed_word_consistent :
    sourceDefWord devU devQ devQ (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle (-1 : ℂ) 0 :: [Real.pi / 2]) =
      phaseRotation devQ (-1 : ℂ) * sourceDefWord devU devQ devQ (0 :: [Real.pi / 2]) := by
  rw [dev_absorbed_word, phaseRotation_devQ, star_neg, star_one, dev_original_word]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  cases a <;> cases b <;> simp

end Instance

section Boundary

/-- Why the word-level normal form is a projector phase and not a global
scalar: on this workspace the non-real terminal base `Complex.I` itself
already acts as `I` on one level and `-I` on the other, so it is not the
scalar word `C I • 1`. -/
private theorem dev_terminal_base_is_projector_phase :
    phasedAlternating devU 1 devQ Complex.I [] = Matrix.diagonal
        (fun c : Bool => if c then (-Complex.I : ℂ) else Complex.I) ∧
      Matrix.diagonal (fun c : Bool => if c then (-Complex.I : ℂ) else Complex.I) ≠
        Matrix.diagonal (fun _ : Bool => Complex.I) := by
  refine ⟨by rw [phasedAlternating, phaseRotation_devQ, dev_star_I], ?_⟩
  intro h
  have e := congrArg (fun M : Matrix Bool Bool ℂ => M true true) h
  simp only [Matrix.diagonal_apply, ite_true] at e
  have hne : -Complex.I ≠ Complex.I := by
    intro hh
    have h2 := congrArg (fun z : ℂ => z * Complex.I) hh
    simp only [neg_mul, Complex.I_mul_I] at h2
    norm_num at h2
  exact absurd e hne

end Boundary

section Response

/-- The original table's response polynomial, computed to explicit
coefficients: `sourcePhaseResponse [0, π/2] = I · (2X² - 1)`. -/
theorem dev_original_response :
    sourcePhaseResponse [0, Real.pi / 2] = C Complex.I * (2 * X ^ 2 - 1) := by
  simp only [sourcePhaseResponse, List.map_cons, List.map_nil, anglePhase_zero_eq,
    anglePhase_half_pi, responseP_cons, responseP_nil, responseQ_cons, responseQ_nil,
    Polynomial.C_1, mul_zero, add_zero, sub_zero, mul_one, dev_star_I, Polynomial.C_neg]
  ring

/-- The absorbed table's response polynomial, computed to explicit
coefficients: `sourcePhaseResponse [π, π/2] = I · (1 - 2X²)`. -/
theorem dev_absorbed_response :
    sourcePhaseResponse [Real.pi, Real.pi / 2] = C Complex.I * (1 - 2 * X ^ 2) := by
  simp only [sourcePhaseResponse, List.map_cons, List.map_nil, anglePhase_pi_eq,
    anglePhase_half_pi, responseP_cons, responseP_nil, responseQ_cons, responseQ_nil,
    Polynomial.C_1, mul_zero, add_zero, sub_zero, mul_one, dev_star_I, Polynomial.C_neg]
  ring

/-- The base-`(-1)` response rotation of the original table gives the same
explicit polynomial as the absorbed table. -/
theorem dev_original_response_rotated :
    C (-1 : ℂ) * sourcePhaseResponse [0, Real.pi / 2] =
      C Complex.I * (1 - 2 * X ^ 2) := by
  rw [dev_original_response, Polynomial.C_neg, Polynomial.C_1]
  ring

/-- The response statement of the construction on the concrete instance. -/
theorem phase_response_for_negative_unit_scalar :
    ∃ θ : ℝ, sourcePhaseResponse (θ :: [Real.pi / 2]) =
      C (-1 : ℂ) * sourcePhaseResponse (0 :: [Real.pi / 2]) :=
  ⟨Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle (-1 : ℂ) 0,
    Qatlib.Concepts.QsvtLinearSolve.AnglesCore.sourcePhaseResponse_absorb (-1 : ℂ) devNeg_isPhase 0 [Real.pi / 2]⟩

end Response

section RangeAction

private theorem dev_word_mul_devQ_fixed :
    devQ * (sourceDefWord devU devQ devQ (0 :: [Real.pi / 2]) * devQ) =
      sourceDefWord devU devQ devQ (0 :: [Real.pi / 2]) * devQ := by
  rw [dev_original_word]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, devQ_apply]
  cases a <;> cases b <;> simp

/-- On the signal range of the split workspace the leading absorbed phase acts
as the scalar `-1`: both sides compute to the explicit diagonal
`diag(-9I, 0)`. -/
private theorem dev_absorbed_range_action :
    sourceDefWord devU devQ devQ (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle (-1 : ℂ) 0 :: [Real.pi / 2]) * devQ =
      (-1 : ℂ) • (sourceDefWord devU devQ devQ (0 :: [Real.pi / 2]) * devQ) ∧
      (sourceDefWord devU devQ devQ (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle (-1 : ℂ) 0 :: [Real.pi / 2]) * devQ) =
        Matrix.diagonal (fun c : Bool => if c then (0 : ℂ) else -9 * Complex.I) := by
  constructor
  · exact Qatlib.Concepts.QsvtLinearSolve.AnglesCore.sourceDefWord_absorb_range devU devQ devQ devQ_projector (-1 : ℂ) devNeg_isPhase 0
      [Real.pi / 2] devQ dev_word_mul_devQ_fixed
  · rw [dev_absorbed_word]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, devQ_apply]
    cases a <;> cases b <;> simp

end RangeAction

section Ledger

/-- The compiled base-one absorbed word and the compiled base-`(-1)` original
charge identical ledgers: two data queries, three macro gates. -/
private theorem dev_compiled_counts :
    adjointQueryCount (compileRealPartQSVT 1 devQ 1 [-Complex.I, Complex.I]) =
      adjointQueryCount (compileRealPartQSVT 1 devQ (-1 : ℂ) [1, Complex.I]) ∧
    adjointGateCount (compileRealPartQSVT 1 devQ 1 [-Complex.I, Complex.I]) =
      adjointGateCount (compileRealPartQSVT 1 devQ (-1 : ℂ) [1, Complex.I]) ∧
    adjointQueryCount (compileRealPartQSVT 1 devQ 1 [-Complex.I, Complex.I]) = 2 ∧
    adjointGateCount (compileRealPartQSVT 1 devQ 1 [-Complex.I, Complex.I]) = 3 := by
  have h := Qatlib.Concepts.QsvtLinearSolve.AnglesCore.compileRealPartQSVT_absorb_counts (1 : Matrix Bool Bool ℂ) devQ (-1 : ℂ) 1
    [Complex.I]
  have h1 := counts_compileRealPartQSVT (1 : Matrix Bool Bool ℂ) devQ 1
    [-Complex.I, Complex.I]
  simp only [List.length_cons, List.length_nil] at h1
  exact ⟨h.1, h.2, h1.1, h1.2⟩

/-- Absorbing a first angle into a two-entry CPP table leaves the four CPP
ledgers unchanged (`(data, P, Q, bit-phase) = (2, 2, 2, 2)` on both tables). -/
theorem dev_cpp_counts :
    cppCounts (cppCompile [fun _ : Unit => Real.pi, fun _ : Unit => Real.pi / 2]) =
      (2, 2, 2, 2) ∧
    cppCounts (cppCompile [fun _ : Unit => 0, fun _ : Unit => Real.pi / 2]) = (2, 2, 2, 2) := by
  constructor
  · simp only [cppCompile_counts, List.length_cons, List.length_nil]
  · have h := Qatlib.Concepts.QsvtLinearSolve.AnglesCore.cppCompile_absorb_counts (fun _ : Unit => (0 : ℝ))
      (fun _ : Unit => Real.pi) [fun _ : Unit => Real.pi / 2]
    rw [← h]
    simp only [cppCompile_counts, List.length_cons, List.length_nil]

end Ledger

section Frame

/-- Isometric frame embedding the one-level signal register into the split
workspace; its range projector is exactly the split projector `devQ`. -/
private def colL : Matrix Bool Unit ℂ :=
  Matrix.of fun h _ => if h = false then (1 : ℂ) else 0

private theorem colL_apply (h : Bool) (u : Unit) :
    colL h u = if h = false then (1 : ℂ) else 0 := rfl

private theorem colL_isIsometry : IsIsometry colL := by
  unfold IsIsometry
  ext u u'
  cases u
  cases u'
  simp [Matrix.conjTranspose_apply, Matrix.mul_apply, colL_apply]

private theorem rangeProjector_colL : rangeProjector colL = devQ := by
  ext a b
  simp only [rangeProjector, Matrix.mul_apply, Matrix.conjTranspose_apply, colL_apply,
    devQ_apply]
  cases a <;> cases b <;> simp

end Frame

section ChannelInstance

open scoped Matrix.Norms.L2Operator

/-- The single-qubit signal state used by the channel instance. -/
private def ψ₀ : QState Unit := fun _ => 1

private theorem ψ₀_normalized : Normalized ψ₀ := by
  unfold Normalized ψ₀
  simp

private theorem compress_colL_one : compress colL (1 : Matrix Bool Bool ℂ) colL = 1 := by
  unfold compress
  rw [Matrix.mul_one]
  exact colL_isIsometry

/-- A legal (1, 1)-block encoding of the zero target on the split workspace:
the identity oracle through the isometric frame. -/
private theorem dev_blockEncoding :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (0 : Matrix Unit Unit ℂ) (1 : Matrix Bool Bool ℂ) colL colL 1 1 := by
  refine ⟨by rw [Matrix.mem_unitaryGroup_iff']; simp, colL_isIsometry, colL_isIsometry,
    one_pos, by norm_num, ?_⟩
  have hcomp : (1 : ℝ) • compress colL (1 : Matrix Bool Bool ℂ) colL = 1 := by
    rw [one_smul, compress_colL_one]
  rw [hcomp, zero_sub, norm_neg]
  exact l2_norm_one_le

private theorem hasRealParity_X : HasRealParity 1 (X : Polynomial ℝ) := by
  have h : (X : Polynomial ℝ).comp (-X) = -X := by
    simp [Polynomial.comp]
  unfold HasRealParity
  rw [h, pow_one, Polynomial.C_neg, Polynomial.C_1, neg_one_mul]

private theorem bounded_X :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(X : Polynomial ℝ).eval x| ≤ 1 := by
  intro x hx
  rw [Polynomial.eval_X, abs_le]
  exact Set.mem_Icc.mp hx

/-- The consumer-channel theorem instantiates on a concrete legal encoding: it
returns the published one-query table `Ψ` with real part of the response equal to
the identity polynomial, and its base-`(-1)`-absorbed counterpart `Θ` with the
numeric CPP ledgers `(1, 0, 2, 1)`, one adjoint query through `devQ`, and the
output of the absorbed word exactly the `(-1)`-rotation of the original's. -/
private theorem dev_absorbed_conditional_channel_instance :
    ∃ Ψ Θ : List ℝ,
      Ψ.length = 1 ∧ Θ.length = 1 ∧
      (∀ x : ℝ, ((sourcePhaseResponse Ψ).eval (x : ℂ)).re = x) ∧
      cppCounts (cppCompile (sourceRealFamily Θ)) = (1, 0, 2, 1) ∧
      adjointQueryCount (compileQSVT devQ devQ 1 (Θ.map anglePhase)) = 1 ∧
      (compress colL (phasedAlternating (1 : Matrix Bool Bool ℂ) devQ devQ 1
          (Θ.map anglePhase)) colL *ᵥ ψ₀ =
        (-1 : ℂ) • (compress colL (phasedAlternating (1 : Matrix Bool Bool ℂ) devQ devQ 1
          (Ψ.map anglePhase)) colL *ᵥ ψ₀)) := by
  obtain ⟨Ψ, Θ, hlenΨ, hlenΘ, hre, _hresp, _hword, hcpp, hqc, hchan⟩ :=
    Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbed_conditional_output_channel (H := Bool) (I := Unit) (O := Unit)
      (0 : Matrix Unit Unit ℂ) (1 : Matrix Bool Bool ℂ) colL colL 1 1 (X : Polynomial ℝ) 1
      dev_blockEncoding (by simp) one_pos (by norm_num) Polynomial.degree_X
      hasRealParity_X bounded_X (-1 : ℂ) devNeg_isPhase
  rw [← rangeProjector_colL]
  refine ⟨Ψ, Θ, hlenΨ, hlenΘ, ?_, ?_, ?_, (hchan ψ₀ ψ₀_normalized).1⟩
  · intro x
    simpa using hre x
  · norm_num at hcpp
    exact hcpp
  · exact hqc

end ChannelInstance

section ChannelMechanics

private theorem anglePhase_absorbed_I : anglePhase (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle Complex.I 0) = Complex.I := by
  rw [Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle_phase Complex.I devI_isPhase 0, anglePhase_zero_eq, mul_one]

/-- Table `[0]`: identity phase factors, the actual word is the data oracle. -/
private theorem dev_word_original :
    phasedAlternating devU devQ devQ 1 [anglePhase 0] = devU := by
  simp [phasedAlternating, anglePhase_zero_eq]

/-- Absorbed table `[π/2]` for the non-real base `I`: the actual word gains one
leading projector-controlled phase. -/
private theorem dev_word_absorbed :
    phasedAlternating devU devQ devQ 1 [anglePhase (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle Complex.I 0)] =
      phaseRotation devQ Complex.I * devU := by
  rw [anglePhase_absorbed_I]
  simp [phasedAlternating, mul_one]

/-- The original channel output, computed entrywise through the isometric
frame: the false level of the oracle, `3`. -/
private theorem dev_output_original :
    compress colL (phasedAlternating devU devQ devQ 1 [anglePhase 0]) colL *ᵥ ψ₀
      = fun _ => (3 : ℂ) := by
  rw [dev_word_original]
  funext u
  cases u
  simp [compress, ψ₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, colL_apply,
    devU_apply, Matrix.conjTranspose_apply]

/-- The absorbed channel output, computed entrywise: the same false level
rotated by `I`, `3I`. -/
private theorem dev_output_absorbed :
    compress colL (phasedAlternating devU devQ devQ 1 [anglePhase (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle Complex.I 0)]) colL *ᵥ ψ₀
      = fun _ => (3 * Complex.I : ℂ) := by
  rw [dev_word_absorbed]
  funext u
  cases u
  simp [compress, ψ₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, colL_apply,
    devU_apply, Matrix.conjTranspose_apply, phaseRotation_devQ, dev_star_I]
  ring

/-- Numeric verification of the channel-level rotation on the split frame: the
absorbed word's output is exactly the `I`-rotation of the original's, and both
general theorem and entrywise computation agree. -/
private theorem dev_channel_rotation_numeric :
    compress colL (phasedAlternating devU devQ devQ 1 [anglePhase (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle Complex.I 0)]) colL *ᵥ ψ₀ =
      Complex.I • (compress colL (phasedAlternating devU devQ devQ 1 [anglePhase 0]) colL *ᵥ ψ₀) ∧
    compress colL (phasedAlternating devU devQ devQ 1 [anglePhase (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbedAngle Complex.I 0)]) colL *ᵥ ψ₀ =
      Complex.I • fun _ => (3 : ℂ) := by
  constructor
  · have h := (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.absorbed_channel_rotation devU colL colL_isIsometry colL
      (1 : Matrix Unit Unit ℂ) Complex.I devI_isPhase 0 [] ψ₀).1
    rw [rangeProjector_colL] at h
    exact h
  · rw [dev_output_absorbed]
    funext u
    cases u
    simp
    ring

end ChannelMechanics

end Qatlib.Tests.QsvtLinearSolvePhaseResponseRegression
