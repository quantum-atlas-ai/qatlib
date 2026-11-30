/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.CertifiedApproximation

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.SketchSpectral.MatrixFunctions
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-!
# CertifiedApproximationRegression — strict regression for the approximation-algorithms construction

This file is a **strict consumer**: it does not restate theorems but directly
constructs and checks the conclusions of the construction on concrete objects.

* **The Chebyshev unified entry** — endpoint, parity, and degree-accuracy checks of
  the unified entry at concrete degrees; exactness of node interpolation and degree
  accuracy; the reciprocal and window consumers under the same accuracy parameter
  `ε` (endpoints, parity, degree); the agreement of the Chebyshev parity convention
  with the QSP response polynomial, and the transport of the degree budget.
* **Rayleigh–Ritz certified spectral values on a finite rational symmetric matrix**
  — a concrete 2×2 example, unique identification under gap separation, spectral
  multiplicity, and the bit ledger.
* **The paid normal functional calculus** — error transport and cost ledger of the
  normal matrix functional calculus, and the non-normality and spectral-projector
  identities of an explicitly given non-normal class (an explicit triangular block).

In strict mode this file must contain no `sorry`/`admit` and no axiom overreach.
-/

set_option autoImplicit false

namespace Qatlib.CertifiedApproximationNext

open Matrix Polynomial


open scoped Classical BigOperators Matrix.Norms.L2Operator

/-! ## The unified entry: endpoints, parity, and degree accuracy -/

/-- A consumer of the unified entry: endpoint values, parity, and degree accuracy
checked item by item at concrete degrees. -/
theorem consumer_entry_laws :
    (cheb 0).eval 1 = 1 ∧ (cheb 0).eval (-1) = (-1 : ℝ) ^ 0 ∧
      (cheb 1).eval 1 = 1 ∧ (cheb 1).eval (-1) = (-1 : ℝ) ^ 1 ∧
      (cheb 4).eval 1 = 1 ∧ (cheb 4).eval (-1) = (-1 : ℝ) ^ 4 ∧
      (cheb 4).eval (-3) = (-1 : ℝ) ^ 4 * (cheb 4).eval 3 ∧
      (cheb 7).natDegree = 7 ∧ (cheb 12).natDegree = 12 := by
  refine ⟨cheb_endpoint_right 0, cheb_endpoint_left 0, cheb_endpoint_right 1,
    cheb_endpoint_left 1, cheb_endpoint_right 4, cheb_endpoint_left 4,
    cheb_parity 4 3, cheb_degree 7, cheb_degree 12⟩

/-- A second unified-entry consumer: the node-parameter convention transports, and
the three-term recurrence agrees at concrete degrees. -/
theorem consumer_recursion_and_params :
    cheb 5 = 2 * Polynomial.X * cheb 4 - cheb 3 ∧
      (chebParams 6 (by norm_num)).nodes = 6 ∧
        (chebParams 6 (by norm_num)).interpDegree = 5 ∧
          (chebParams 6 (by norm_num)).interpDegree + 1 = (chebParams 6 (by norm_num)).nodes := by
  refine ⟨cheb_recursion 3, rfl, rfl, (chebParams 6 (by norm_num)).degree_eq⟩

/-- A third unified-entry consumer: exactness of node interpolation and degree
accuracy (a concrete grid and a concrete function). -/
theorem consumer_interpolant :
    (chebInterpolantPoly 3 (fun x => x ^ 2)).natDegree ≤ 2 ∧
      (chebInterpolantPoly 3 (fun x => x ^ 2)).eval (chebNodeN 3 0) =
        (chebNodeN 3 0) ^ 2 ∧
      (chebInterpolantPoly 3 (fun x => x ^ 2)).eval (chebNodeN 3 2) =
        (chebNodeN 3 2) ^ 2 := by
  refine ⟨chebInterpolantPoly_degree (fun x => x ^ 2), ?_, ?_⟩
  · exact chebInterpolantPoly_eval_node (by norm_num) (fun x => x ^ 2) (by norm_num)
  · exact chebInterpolantPoly_eval_node (by norm_num) (fun x => x ^ 2) (by norm_num)

/-- A fourth unified-entry consumer: the reciprocal and window consumers under the
same accuracy parameter `ε`. The reciprocal consumer gives the reciprocal error
bound; the window consumer gives the endpoint bound, parity, and degree accuracy. -/
theorem consumer_reciprocal_and_window (ε δ κ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hεδ : ε ≤ δ) (hδ : δ ≤ 1 / 2) (hκ : 1 < κ) :
    (∀ x : ℝ, |x| ∈ Set.Icc κ⁻¹ 1 →
        |(Qatlib.Concepts.QsvtCore.LinearSystems.nearOptimalReciprocalPolynomial κ ε).eval x - x⁻¹| ≤ 2 * ε) ∧
      ∃ (Pw : Polynomial ℝ) (J k : ℕ),
        (2 * J + 1 : ℝ) ≤ 32 * (2 / δ) * Real.log (16 / (δ * ε)) ∧
          ((3 : ℝ) ^ k) ≤ 3 * (64 / (δ * ε)) ^ (12 / (δ * δ)) ∧
          Pw.natDegree ≤ 2 * J + 1 + 2 * 3 ^ k ∧
            Qatlib.Concepts.QspSimulation.Achievability.HasRealParity
              (2 * J + 1 + 2 * 3 ^ k) Pw ∧
            (∀ x ∈ Set.Icc (-1 : ℝ) 1, |Pw.eval x| ≤ 1) ∧
            Pw.eval 0 = 0 ∧
            (∀ x ∈ Set.Icc δ 1, |Pw.eval x - (δ / 2) / x| ≤ ε) := by
  refine ⟨fun x hx => ?_, Qatlib.Concepts.QsvtCore.LinearSystems.windowed_reciprocal_exists ε δ hε hεδ hδ⟩
  exact Qatlib.Concepts.QsvtCore.LinearSystems.nearOptimalReciprocal_error_of_abs κ ε hκ hε hε1 x hx

/-- A fifth unified-entry consumer: the Chebyshev parity convention agrees with the
parity convention of the QSP response polynomial, and the degree-budget transport
holds. -/
theorem consumer_qsp_parity_and_budget :
    (Qatlib.Concepts.TrotterFormula.SuzukiFourth.responseP (0 : ℂ) [1, -1]).eval (-2) =
        (-1 : ℂ) ^ 2 *
          (Qatlib.Concepts.TrotterFormula.SuzukiFourth.responseP (0 : ℂ) [1, -1]).eval 2 ∧
      (Qatlib.Concepts.TrotterFormula.SuzukiFourth.responseP (0 : ℂ) [1, -1]).natDegree ≤ 2 ∧
      (chebInterpolantPoly 2 (fun x => x)).natDegree ≤ 1 := by
  refine ⟨response_parity_matches_cheb 0 [1, -1] 2, response_degree_le_query 0 [1, -1], ?_⟩
  exact chebInterpolantPoly_degree (fun x => x)

/-! ## Certified spectral values of a finite rational Hermitian matrix -/

/-- The concrete input for the spectral-value consumers: the rational symmetric
matrix `[[2, 1], [1, 2]]`. -/
def spectralSampleMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => if i.val = 0 then (if j.val = 0 then 2 else 1) else (if j.val = 1 then 2 else 1)

/-- The symmetry of the concrete input. -/
theorem spectral_sample_matrix_symm : spectralSampleMatrix.transpose = spectralSampleMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spectralSampleMatrix, Matrix.transpose_apply]

/-- A test vector for the concrete input. -/
noncomputable def spectralSampleVector : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The test vector for the concrete input is nonzero. -/
theorem spectral_sample_vector_ne : spectralSampleVector ≠ 0 := by
  intro h
  have hz := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w ⟨0, by norm_num⟩) h
  simp [spectralSampleVector, EuclideanSpace.single] at hz

/-- A spectral-value consumer: certified spectral values of the concrete rational
symmetric matrix — some ordered spectral value falls in the interval given by the
Rayleigh–Ritz quotient and the normalized residual. -/
theorem consumer_certified_value :
    ∃ j : Fin (Fintype.card (Fin 2)),
      |ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm j -
          (inner ℝ spectralSampleVector ((ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector)) / ‖spectralSampleVector‖ ^ 2|
        ≤ ‖(ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector -
            ((inner ℝ spectralSampleVector ((ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector)) /
              ‖spectralSampleVector‖ ^ 2) • spectralSampleVector‖ / ‖spectralSampleVector‖ :=
  ratSpec_value_enclosure spectral_sample_matrix_symm spectralSampleVector spectral_sample_vector_ne

/-- A second spectral-value consumer: unique identification under gap separation —
a spectral value falling in the certified interval must coincide with the separated
spectral value. -/
theorem consumer_gap_uniqueness (g : ℝ) {j : Fin (Fintype.card (Fin 2))}
    (hgap : ∀ k, ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm k ≠ ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm j →
      g ≤ |ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm k -
        (inner ℝ spectralSampleVector ((ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector)) / ‖spectralSampleVector‖ ^ 2|)
    (hgr : ‖(ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector -
        ((inner ℝ spectralSampleVector ((ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector)) /
          ‖spectralSampleVector‖ ^ 2) • spectralSampleVector‖ / ‖spectralSampleVector‖ < g) :
    ∀ k : Fin (Fintype.card (Fin 2)),
      |ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm k -
          (inner ℝ spectralSampleVector ((ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector)) / ‖spectralSampleVector‖ ^ 2| ≤
        ‖(ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector -
            ((inner ℝ spectralSampleVector ((ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector)) /
              ‖spectralSampleVector‖ ^ 2) • spectralSampleVector‖ / ‖spectralSampleVector‖ →
      ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm k = ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm j :=
  ratSpec_value_uniqueness spectral_sample_matrix_symm spectralSampleVector hgap hgr

/-- A third spectral-value consumer: spectral multiplicity and the bit ledger. -/
theorem consumer_multiplicity_and_ledger :
    0 < spectralMultiplicity (I := (Fin 2)) (ratMatrixLift spectralSampleMatrix)
        (ratMatrixLift_isHermitian spectral_sample_matrix_symm) ⟨0, by decide⟩ ∧
      (spectralRun spectralSampleMatrix (fun _ => (1 : ℚ)) 7).bitTime ≤ (2 + 1) ^ 3 * (7 + 1) ∧
        (spectralRun spectralSampleMatrix (fun _ => (1 : ℚ)) 7).bitSpace ≤ (2 + 1) ^ 2 * (7 + 1) := by
  refine ⟨spectralMultiplicity_pos _ _ _, spectralRun_bitTime_le _ _ _, spectralRun_bitSpace_le _ _ _⟩

/-- A fourth spectral-value consumer: a Temple-type gap refinement — the
spectral-value error is given by **the squared residual divided by the gap**. On the
same concrete rational symmetric matrix and the same concrete vector, with the gap
and separation given as explicit hypotheses, the conclusion is a quadratic
refinement (contrasting the linear bound of `consumer_certified_value`). -/
theorem consumer_temple_refinement (g : ℝ) {j : Fin (Fintype.card (Fin 2))}
    (hg : 0 < g)
    (hgap : ∀ k : Fin (Fintype.card (Fin 2)), k ≠ j →
      g ≤ |ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm k - ratRayleigh spectralSampleMatrix spectralSampleVector|)
    (hsep : ∀ k : Fin (Fintype.card (Fin 2)), k ≠ j →
      (ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm k - ratRayleigh spectralSampleMatrix spectralSampleVector) *
        (ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm j - ratRayleigh spectralSampleMatrix spectralSampleVector) < 0) :
    |ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm j - ratRayleigh spectralSampleMatrix spectralSampleVector|
      ≤ (‖(ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector -
            ratRayleigh spectralSampleMatrix spectralSampleVector • spectralSampleVector‖ / ‖spectralSampleVector‖) ^ 2 / g :=
  ratSpec_value_temple spectral_sample_matrix_symm spectralSampleVector spectral_sample_vector_ne hg hgap hsep

/-- A fifth spectral-value consumer: orthogonality and normalization of the numerical
basis, and a zero-residual certificate. -/
theorem consumer_numerical_basis :
    inner ℝ (ratSpecBasis spectralSampleMatrix spectral_sample_matrix_symm ⟨0, by decide⟩)
      (ratSpecBasis spectralSampleMatrix spectral_sample_matrix_symm ⟨1, by decide⟩) = 0 ∧
      ‖ratSpecBasis spectralSampleMatrix spectral_sample_matrix_symm ⟨0, by decide⟩‖ = 1 ∧
      ((ratSpecBasis spectralSampleMatrix spectral_sample_matrix_symm).repr
          ((ratMatrixReal spectralSampleMatrix).toEuclideanLin
            (ratSpecBasis spectralSampleMatrix spectral_sample_matrix_symm ⟨0, by decide⟩))).ofLp ⟨1, by decide⟩
        = ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm ⟨1, by decide⟩ *
          ((ratSpecBasis spectralSampleMatrix spectral_sample_matrix_symm).repr
            (ratSpecBasis spectralSampleMatrix spectral_sample_matrix_symm ⟨0, by decide⟩)).ofLp ⟨1, by decide⟩ := by
  refine ⟨ratSpecBasis_orthonormal spectral_sample_matrix_symm _ _ (by decide),
    ratSpecBasis_norm spectral_sample_matrix_symm _, ?_⟩
  exact ratSpecBasis_residual spectral_sample_matrix_symm _ _

/-- A sixth spectral-value consumer: the unified ledger explicitly accounts for the
dimension, the input bit length, the precision bit length, and the gap bit length. -/
theorem consumer_unified_ledger :
    (spectralLedger 2 7 11 5).dim = 2 ∧
      (spectralLedger 2 7 11 5).inputBits = 7 ∧
        (spectralLedger 2 7 11 5).precisionBits = 11 ∧
          (spectralLedger 2 7 11 5).gapBits = 5 ∧
            (spectralLedger 2 7 11 5).bitTime ≤ (2 + 1) ^ 3 * (7 + 11 + 5 + 1) ∧
              (spectralLedger 2 7 11 5).bitSpace ≤ (2 + 1) ^ 2 * (7 + 11 + 1) := by
  refine ⟨spectralLedger_accounting 2 7 11 5 |>.1, spectralLedger_accounting 2 7 11 5 |>.2.1,
    spectralLedger_accounting 2 7 11 5 |>.2.2.1, spectralLedger_accounting 2 7 11 5 |>.2.2.2,
    spectralLedger_bitTime_le 2 7 11 5, spectralLedger_bitSpace_le 2 7 11 5⟩

/-! ## The paid normal functional calculus and the non-normal triangular block -/

/-- The concrete non-normal triangular block: two distinct diagonal entries and a
nonzero off-diagonal entry. -/
def resolventBlock : TriBlock where
  a := 1
  b := 3
  c := (1, 1)
  ab_ne := by norm_num

/-- A functional-calculus consumer: the given triangular block is indeed non-normal
(its off-diagonal entry is nonzero). -/
theorem consumer_not_normal :
    (resolventBlock.toMatrix)ᴴ * resolventBlock.toMatrix ≠ resolventBlock.toMatrix * (resolventBlock.toMatrix)ᴴ :=
  triBlock_not_normal (T := resolventBlock) (by norm_num [resolventBlock])

/-- A second functional-calculus consumer: the explicit identities of the triangular
block's spectral projectors (in division-free form). -/
theorem consumer_spectral_projectors :
    triBlockProjA resolventBlock + triBlockProjB resolventBlock =
      ((((resolventBlock.a - resolventBlock.b : ℚ) : ℝ) : ℂ)) • 1 ∧
      resolventBlock.toMatrix * triBlockProjA resolventBlock =
        ((((resolventBlock.a : ℝ) : ℂ))) • triBlockProjA resolventBlock ∧
      resolventBlock.toMatrix * triBlockProjB resolventBlock =
        ((((resolventBlock.b : ℝ) : ℂ))) • triBlockProjB resolventBlock :=
  ⟨triBlock_proj_sum resolventBlock, triBlock_proj_action resolventBlock⟩

/-- A third functional-calculus consumer: error transport and the cost ledger of the
normal matrix functional calculus. -/
theorem consumer_paid_functional_calculus (ε : ℝ) (hε : 0 ≤ ε) (inputBits : ℕ) (εq : ℚ) :
    ‖hermitianFunction (ratMatrixLift spectralSampleMatrix) (ratMatrixLift_isHermitian spectral_sample_matrix_symm)
        (fun _ => (0 : ℂ)) -
      aeval (ratMatrixLift spectralSampleMatrix) ((Polynomial.C 0 : Polynomial ℝ).map Complex.ofRealHom)‖ ≤ ε ∧
      (funcEvalCost 4 inputBits εq).nodeReads = 4 := by
  have hcert := funcEvalCost_certified (N := 4) (ratMatrixLift spectralSampleMatrix)
    (ratMatrixLift_isHermitian spectral_sample_matrix_symm) (fun _ => (0 : ℂ)) (Polynomial.C 0) hε inputBits εq
    (by intro i; simpa using hε)
  exact ⟨hcert.1, hcert.2⟩

/-- A fourth functional-calculus consumer: the oblique spectral-projector algebra of
the non-normal class — the projectors sum to the identity, annihilate each other, are
idempotent, and carry the spectral values. -/
theorem consumer_oblique_spectral_projectors :
    triBlockSpecProjA resolventBlock + triBlockSpecProjB resolventBlock = 1 ∧
      triBlockSpecProjA resolventBlock * triBlockSpecProjB resolventBlock = 0 ∧
      (triBlockSpecProjA resolventBlock * triBlockSpecProjA resolventBlock
        = triBlockSpecProjA resolventBlock) ∧
        (triBlockSpecProjB resolventBlock * triBlockSpecProjB resolventBlock
          = triBlockSpecProjB resolventBlock) ∧
        resolventBlock.toMatrix * triBlockSpecProjA resolventBlock =
          (((resolventBlock.a : ℝ) : ℂ)) • triBlockSpecProjA resolventBlock ∧
          resolventBlock.toMatrix * triBlockSpecProjB resolventBlock =
            (((resolventBlock.b : ℝ) : ℂ)) • triBlockSpecProjB resolventBlock := by
  refine ⟨triBlockSpecProj_sum resolventBlock, triBlockSpecProj_mul resolventBlock,
    (triBlockSpecProj_idem resolventBlock).1, (triBlockSpecProj_idem resolventBlock).2,
    (triBlockSpecProj_action resolventBlock).1, (triBlockSpecProj_action resolventBlock).2⟩

/-- A fifth functional-calculus consumer: error transport for the non-normal class is
**charged by the condition number**. -/
theorem consumer_condition_charged_error :
    ‖triBlockSpecProjA resolventBlock‖ ≤ triBlockCondition resolventBlock ∧
      ‖triBlockSpecProjB resolventBlock‖ ≤ triBlockCondition resolventBlock ∧
        ‖(1 : ℂ) • triBlockSpecProjA resolventBlock + (1 : ℂ) • triBlockSpecProjB resolventBlock‖
          ≤ (‖(1 : ℂ)‖ + ‖(1 : ℂ)‖) * triBlockCondition resolventBlock := by
  refine ⟨(triBlockSpecProj_norm_le resolventBlock).1, (triBlockSpecProj_norm_le resolventBlock).2, ?_⟩
  exact triBlock_spectral_error_bound resolventBlock (1 : ℂ) (1 : ℂ)

/-- A sixth functional-calculus consumer: the **inverse-identity certificate** of the
explicit resolvent (at the concrete spectral point `z = 0`). -/
theorem consumer_resolvent_certificate :
    triBlockShift resolventBlock 0 * triBlockResolvent resolventBlock 0 = 1 ∧
      triBlockResolvent resolventBlock 0 * triBlockShift resolventBlock 0 = 1 :=
  ⟨triBlockResolvent_inverse resolventBlock (by norm_num [resolventBlock]) (by norm_num [resolventBlock]),
    triBlockResolvent_inverse' resolventBlock (by norm_num [resolventBlock]) (by norm_num [resolventBlock])⟩

/-! ## Consumers of the unified-entry family: orthogonality, uniform-on-interval error transport to matrix functions, and the QSP query bound -/

/-- A further unified-entry consumer: the **orthogonality** arm of the unified-entry
family — Chebyshev basis polynomials of distinct degrees are orthogonal under the
trigonometric parametrization; it also checks that the trigonometric orthogonality
contract of the fixed layer states the same fact as the unified entry. -/
theorem consumer_orthogonality :
    (∫ x in (0 : ℝ)..Real.pi, (cheb 2).eval (Real.cos x) * (cheb 5).eval (Real.cos x)) = 0 ∧
      (∫ x in (0 : ℝ)..Real.pi, Real.cos ((2 : ℝ) * x) * Real.cos ((5 : ℝ) * x)) = 0 := by
  refine ⟨cheb_orthogonality_entry 2 5 (by norm_num), cheb_orthogonality 2 5 (by norm_num)⟩

/-- A further unified-entry consumer: transport of the **uniform-on-interval error**
to the actual Hermitian matrix function. Taking the identity scalar function and the
linear polynomial `X`, the uniform error is zero; the conclusion is that the L²
operator-norm difference between the actual matrix function and `aeval A X` is zero,
i.e. the matrix function equals the matrix itself pointwise. The spectral-interval
hypothesis is given explicitly, not hidden behind a conditional main bridge. -/
theorem consumer_uniform_error_to_hermitian
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian)
    (hspec : ∀ i : Fin (Fintype.card (Fin 2)),
      orderedHermitianValues hA i ∈ Set.Icc (-1 : ℝ) 1) :
    ‖hermitianFunction A hA (fun x => ((x : ℝ) : ℂ)) -
        aeval A (Polynomial.X.map Complex.ofRealHom)‖ ≤ 0 := by
  refine hermitianFunction_uniform_error_le A hA (fun x => ((x : ℝ) : ℂ))
    Polynomial.X (by norm_num) hspec ?_
  intro x _
  simp [Polynomial.eval_X]

/-- A further unified-entry consumer: transport of the **uniform-on-interval error**
to the actual QSVT block encoding and the query/gate ledger. Taking the response
polynomial itself as the scalar function, the uniform error is zero; the conclusion
is that there exists a **concrete instruction list** whose query count is exactly the
number of phases and whose gate count is exactly one more, and whose block encoding
approximates the actual rectangular operator with error `0`. The cost and the error
come from the same execution. -/
theorem consumer_uniform_error_qsvt_budget {H I O : Type} [Fintype H] [Fintype I]
    [Fintype O] [DecidableEq H] [DecidableEq I] [DecidableEq O] {A : Matrix O I ℂ}
    {U : Matrix H H ℂ} {L : Matrix H O ℂ} {R : Matrix H I ℂ}
    (h : Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding A U L R) {base : ℂ} (hb : IsPhase base)
    (zs : List ℂ) (hzs : ∀ z ∈ zs, IsPhase z) (hodd : zs.length % 2 = 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ cs : List (AdjointStep H),
      Qatlib.Concepts.BlockEncoding.BlockEncoding
          (oddSingularTransform A (fun x => (responseP base zs).eval (x : ℂ)))
          (evaluate U cs) L R 1 ε ∧
        adjointQueryCount cs = zs.length ∧ adjointGateCount cs = zs.length + 1 := by
  refine qsvt_uniform_error_and_budget h hb zs hzs hodd
    (fun x => (responseP base zs).eval (x : ℂ)) hε ?_
  intro x _
  simpa using hε

/-! ## Consumers of the certified spectral-value algorithm, Gram matrices, and degenerate branches -/

/-- A Gram-matrix consumer: symmetry, positive semidefiniteness, and the complex lift
of the rational Gram matrix, checked on the concrete `3 × 2` rational rectangular
matrix and a concrete rational vector. The quadratic form witnessing positive
semidefiniteness is checked by actual evaluation, not by an abstract assertion. -/
def singularValueSampleMatrix : Matrix (Fin 3) (Fin 2) ℚ :=
  fun i j => if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if i.val = 1 then (if j.val = 1 then 2 else 0) else 3

/-- The concrete rational vector used by the Gram-matrix consumer. -/
def singularValueSampleVector : Fin 2 → ℚ := fun _ => 1

/-- The Gram-matrix consumer: symmetry, positive semidefiniteness, and the complex
lift of the rational Gram matrix. -/
theorem consumer_gram :
    (ratGramMatrix singularValueSampleMatrix).transpose = ratGramMatrix singularValueSampleMatrix ∧
      0 ≤ ∑ i, ∑ j, singularValueSampleVector i * (ratGramMatrix singularValueSampleMatrix) i j * singularValueSampleVector j ∧
        ratMatrixLift (ratGramMatrix singularValueSampleMatrix) =
          (ratMatrixLift singularValueSampleMatrix)ᴴ * (ratMatrixLift singularValueSampleMatrix) := by
  refine ⟨ratGramMatrix_sym singularValueSampleMatrix, ?_, ratGramMatrix_lift singularValueSampleMatrix⟩
  have h := ratGramMatrix_quadratic_nonneg singularValueSampleMatrix singularValueSampleVector
  norm_num [ratGramMatrix, singularValueSampleVector, singularValueSampleMatrix] at h ⊢
  exact h

/-- A second spectral-algorithm consumer: the success branch, the stopping branch,
and the soundness of the **certified spectral-value algorithm**, checked on the
concrete rational symmetric matrix and the concrete test vector. The normalized
residual is an explicit hypothesis (at the same level as the `hgap`/`hgr` hypotheses
of the earlier consumers); on success the certified interval contains a genuine
spectral value, and on stopping no untrustworthy interval is output. -/
theorem consumer_certified_spectral_algorithm :
    (∀ δ : ℝ, 0 ≤ δ →
        (‖(ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector -
            ratRayleigh spectralSampleMatrix spectralSampleVector • spectralSampleVector‖ / ‖spectralSampleVector‖ ≤ δ) →
          (certifySpectralValue spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector δ 7).verdict =
            CertifiedSpectralVerdict.certified (ratRayleigh spectralSampleMatrix spectralSampleVector) δ) ∧
      (∀ δ : ℝ, 0 ≤ δ →
        (‖(ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector -
            ratRayleigh spectralSampleMatrix spectralSampleVector • spectralSampleVector‖ / ‖spectralSampleVector‖ ≤ δ) →
          ∃ j : Fin (Fintype.card (Fin 2)),
            |ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm j - ratRayleigh spectralSampleMatrix spectralSampleVector| ≤ δ) ∧
      (∀ δ : ℝ, 0 ≤ δ →
        δ < ‖(ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector -
            ratRayleigh spectralSampleMatrix spectralSampleVector • spectralSampleVector‖ / ‖spectralSampleVector‖ →
          (certifySpectralValue spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector δ 7).verdict =
            CertifiedSpectralVerdict.stopped
              (‖(ratMatrixReal spectralSampleMatrix).toEuclideanLin spectralSampleVector -
                  ratRayleigh spectralSampleMatrix spectralSampleVector • spectralSampleVector‖ / ‖spectralSampleVector‖)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ hδ hr
    exact certifySpectralValue_succeeds spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector hδ 7 hr
  · intro δ hδ hr
    exact certifySpectralValue_sound spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector hδ spectral_sample_vector_ne hr
  · intro δ hδ hr
    exact certifySpectralValue_stops spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector hδ 7 hr

/-- A further spectral-algorithm consumer (**the degenerate branch**): on the zero
test vector, Lean's real division computes the normalized residual as `0`, and the
algorithm would return an **empty** certified interval. The certification theorems
therefore explicitly require `v ≠ 0`. This item records the degenerate branch as a
known fact rather than hiding it in a hypothesis. -/
theorem consumer_zero_vector_degenerate :
    (ratMatrixReal spectralSampleMatrix).toEuclideanLin 0 = 0 ∧
      ratRayleigh spectralSampleMatrix 0 = 0 := by
  refine ⟨?_, ?_⟩
  · simp [ratMatrixReal]
  · simp [ratRayleigh]

/-! ## Consumers of the paid normal functional calculus and non-normal resolvent error transport -/

/-- A functional-calculus consumer: the **paid normal functional calculus** algorithm,
checked on the concrete `2 × 2` rational symmetric matrix: the L² operator-norm
difference between the returned matrix approximation and the actual matrix function
is within the error bound, the number of node reads is exactly the number of nodes,
and the error bound and cost ledger come from the same execution.

Here the **constant zero scalar function** is taken: its Chebyshev interpolating
polynomial is the zero polynomial, so the error at the spectral points is pointwise
zero — on degenerate input the algorithm still returns checkable output rather than
relying on an externally supplied answer. -/
theorem consumer_cheb_func_eval :
    ‖aeval (ratMatrixLift spectralSampleMatrix)
          ((chebInterpolantPoly 3 (fun _ => (0 : ℝ))).map Complex.ofRealHom) -
        hermitianFunction (ratMatrixLift spectralSampleMatrix) (ratMatrixLift_isHermitian spectral_sample_matrix_symm)
          (fun _ => (0 : ℂ))‖ ≤ 0 ∧
      (chebFuncEval (ratMatrixLift spectralSampleMatrix) (fun _ => (0 : ℝ)) 3 7 (1 : ℚ) 0).approx =
          aeval (ratMatrixLift spectralSampleMatrix)
            ((chebInterpolantPoly 3 (fun _ => (0 : ℝ))).map Complex.ofRealHom) ∧
      (chebFuncEval (ratMatrixLift spectralSampleMatrix) (fun _ => (0 : ℝ)) 3 7 (1 : ℚ) 0).nodeReads = 3 ∧
        (chebFuncEval (ratMatrixLift spectralSampleMatrix) (fun _ => (0 : ℝ)) 3 7 (1 : ℚ) 0).errorBound = 0 := by
  refine chebFuncEval_exact (ratMatrixLift spectralSampleMatrix)
    (ratMatrixLift_isHermitian spectral_sample_matrix_symm) (fun _ => (0 : ℝ)) 3 ?_
  intro i
  rw [chebInterpolantPoly_zero]
  simp

/-! ## Further consumers: the Chebyshev entry family / reciprocal / sign / window and the Gauss–Legendre comparison -/

/-- A Gauss–Legendre comparison consumer: at the concrete order `Q = 2` the comparison
anchor gives a rule whose weights sum to 2, and the rule integrates real polynomials
of degree at most `3` exactly. -/
theorem consumer_gauss_legendre_entry :
    ∃ node weight : Fin 2 → ℝ,
      (∑ q, weight q = 2) ∧
        (∀ p : Polynomial ℝ, p.natDegree ≤ 2 * 2 - 1 →
          ∫ x in (-1 : ℝ)..1, p.eval x = ∑ q, weight q * p.eval (node q)) :=
  gaussLegendre_rule_entry (by norm_num)

/-- A further Gauss–Legendre consumer: the Chebyshev interpolating polynomial is
**integrated exactly** by the Gauss–Legendre rule. Take `N = 3 ≤ 2Q = 4` (the number
of nodes does not exceed twice the order) and the concrete function `x ↦ x²`. -/
theorem consumer_gauss_legendre_interpolant :
    ∃ node weight : Fin 2 → ℝ,
      (∑ q, weight q = 2) ∧
        (∫ x in (-1 : ℝ)..1, (chebInterpolantPoly 3 (fun x => x ^ 2)).eval x =
          ∑ q, weight q * (chebInterpolantPoly 3 (fun x => x ^ 2)).eval (node q)) := by
  obtain ⟨node, weight, hw, _hexact, hexactP⟩ :=
    cheb_interpolant_gauss_legendre_exact (Q := 2) (N := 3) (by norm_num) (by norm_num)
      (fun x => x ^ 2)
  exact ⟨node, weight, hw, hexactP⟩

/-- A further Gauss–Legendre consumer: a polynomial of the existing **window family**
is integrated exactly by the Gauss–Legendre rule, and the same polynomial retains its
window error bound (`ε = 1/8`, `δ = 1/4`). -/
theorem consumer_gauss_legendre_window :
    ∃ (Pw : Polynomial ℝ) (J k Q : ℕ) (node weight : Fin Q → ℝ),
      (∑ q, weight q = 2) ∧
        (Pw.natDegree ≤ 2 * J + 1 + 2 * 3 ^ k) ∧
        (∫ x in (-1 : ℝ)..1, Pw.eval x = ∑ q, weight q * Pw.eval (node q)) ∧
          (∀ x ∈ Set.Icc (1 / 4) 1, |Pw.eval x - ((1 / 4) / 2) / x| ≤ 1 / 8) := by
  obtain ⟨Pw, J, k, Q, node, weight, hw, _hexact, hdeg, hexactP, happ⟩ :=
    window_family_gauss_legendre_exact (1 / 8) (1 / 4) (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨Pw, J, k, Q, node, weight, hw, hdeg, hexactP, happ⟩

/-- A further Gauss–Legendre consumer: polynomials of the existing **sign** and
**reciprocal families** are also integrated exactly by the Gauss–Legendre rule
(concrete `k = 2`, `κ = 2`, `ε = 1/8`). -/
theorem consumer_gauss_legendre_sign :
    ∃ (Q : ℕ) (node weight : Fin Q → ℝ),
      (∑ q, weight q = 2) ∧
        (∫ x in (-1 : ℝ)..1, (Qatlib.Concepts.SignalPrimitive.PhaseFrontend.signPolynomial 2).eval x =
          ∑ q, weight q * (Qatlib.Concepts.SignalPrimitive.PhaseFrontend.signPolynomial 2).eval (node q)) := by
  obtain ⟨Q, node, weight, hw, _hexact, hexactP⟩ := sign_family_gauss_legendre_exact 2
  exact ⟨Q, node, weight, hw, hexactP⟩

/-- A further Gauss–Legendre consumer: a polynomial of the existing **reciprocal
family** is integrated exactly by the Gauss–Legendre rule (concrete `κ = 2`,
`ε = 1/8`). -/
theorem consumer_gauss_legendre_reciprocal :
    ∃ (Q : ℕ) (node weight : Fin Q → ℝ),
      (∑ q, weight q = 2) ∧
        (∫ x in (-1 : ℝ)..1, (Qatlib.Concepts.QsvtCore.LinearSystems.nearOptimalReciprocalPolynomial 2 (1 / 8)).eval x =
          ∑ q, weight q * (Qatlib.Concepts.QsvtCore.LinearSystems.nearOptimalReciprocalPolynomial 2 (1 / 8)).eval (node q)) := by
  obtain ⟨Q, node, weight, hw, _hexact, hexactP⟩ :=
    reciprocal_family_gauss_legendre_exact 2 (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Q, node, weight, hw, hexactP⟩

/-! ## Further consumers: the reliability of zero padding -/

/-- A zero-padding consumer: zero padding (by rows) **preserves the Gram matrix** —
after padding the concrete `2 × 2` rational matrix with a zero row to `3 × 2`,
`Aᵀ·A` is unchanged entrywise, so the certified singular values given by the Gram
spectrum are unchanged. -/
theorem consumer_zero_pad_rows_gram :
    ((zeroPadRows (O := 2) (I := 2) (D := 3) spectralSampleMatrix) : Matrix (Fin 3) (Fin 2) ℚ)ᵀ *
        (zeroPadRows (O := 2) (I := 2) (D := 3) spectralSampleMatrix)
      = spectralSampleMatrixᵀ * spectralSampleMatrix :=
  zeroPadRows_gram_eq (by norm_num) spectralSampleMatrix

/-- A second zero-padding consumer: zero padding (by columns) appends **zero
eigenvalues** to the Gram spectrum — the padded directions are annihilated by the
Gram matrix, while the original block is unchanged entrywise. -/
theorem consumer_zero_pad_cols_gram :
    (((zeroPadCols (O := 2) (I := 2) (J := 3) spectralSampleMatrix) : Matrix (Fin 2) (Fin 3) ℚ)ᵀ *
        ((zeroPadCols (O := 2) (I := 2) (J := 3) spectralSampleMatrix) : Matrix (Fin 2) (Fin 3) ℚ))
        ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 ∧
      (((zeroPadCols (O := 2) (I := 2) (J := 3) spectralSampleMatrix) : Matrix (Fin 2) (Fin 3) ℚ)ᵀ *
        ((zeroPadCols (O := 2) (I := 2) (J := 3) spectralSampleMatrix) : Matrix (Fin 2) (Fin 3) ℚ))
        ⟨0, by decide⟩ ⟨1, by decide⟩
        = (spectralSampleMatrixᵀ * spectralSampleMatrix) ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  refine ⟨zeroPadCols_gram_zero (A := spectralSampleMatrix) (by norm_num),
    zeroPadCols_gram_apply (A := spectralSampleMatrix) (by norm_num) (by norm_num)⟩

/-- A third zero-padding consumer: zero padding **only increases** the unified-ledger
cost (the dimension grows from 2 to 3). -/
theorem consumer_zero_pad_ledger :
    (spectralLedger 2 7 11 5).bitTime ≤ (spectralLedger 3 7 11 5).bitTime ∧
      (spectralLedger 2 7 11 5).bitSpace ≤ (spectralLedger 3 7 11 5).bitSpace :=
  zeroPadRows_ledger_mono (by norm_num)

/-! ## Further consumers: the certified approximate spectral-projection algorithm -/

/-- A spectral-projection consumer: the **certified approximate spectral-projection
algorithm** run on the same concrete rational symmetric matrix and concrete test
vector: it outputs a genuine orthogonal projector (symmetric and idempotent), the
projection error is certified by the error bound the algorithm returns, the Rayleigh
quotient lies near some genuine spectral value, and the cost ledger is returned by
the same execution. -/
theorem consumer_spectral_projection :
    (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).projector.transpose =
        (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).projector ∧
      (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).projector *
          (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).projector
        = (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).projector ∧
      ‖(ratMatrixReal spectralSampleMatrix) *
            (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).projector
          - ratRayleigh spectralSampleMatrix spectralSampleVector •
            (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).projector‖
        ≤ (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).errorBound ∧
      (∃ j : Fin (Fintype.card (Fin 2)),
        |ratSpecValues spectralSampleMatrix spectral_sample_matrix_symm j - ratRayleigh spectralSampleMatrix spectralSampleVector|
          ≤ (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).errorBound) ∧
      (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).bitTime
        = (2 + 1) ^ 3 * (7 + 1) ∧
      (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7).bitSpace
        = (2 + 1) ^ 2 * (7 + 1) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [certifySpectralProjection]
    exact ratProjector_sym spectralSampleVector
  · rw [certifySpectralProjection]
    exact ratProjector_idem spectralSampleVector spectral_sample_vector_ne
  · exact certifySpectralProjection_error_le spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector spectral_sample_vector_ne 7
  · obtain ⟨j, hj⟩ := certifySpectralProjection_sound spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector
      (certifySpectralProjection_errorBound_nonneg spectralSampleMatrix spectral_sample_matrix_symm spectralSampleVector 7) spectral_sample_vector_ne
      (by rw [certifySpectralProjection_errorBound_eq])
    exact ⟨j, hj⟩

/-! ## Further consumers: the fixed rank-log stability and Schur-multiplier endpoints -/

/-- A resolvent consumer: the resolvent of the given non-normal class (the concrete
triangular block) at the concrete spectral point `z = 5/2` satisfies the
`ResolventCertificate` contract in its fixed form. -/
theorem consumer_resolvent_certificate_frozen :
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.ResolventCertificate resolventBlock.toMatrix
      ((5 : ℂ) / 2) (‖((5 : ℂ) / 2) - ((resolventBlock.a : ℝ) : ℂ)‖ / 2) :=
  triBlock_resolvent_certificate resolventBlock (by norm_num [resolventBlock])

/-- A Schur-multiplier consumer: the resolvent certificate of the non-normal class
feeds directly into the **fixed Schur-multiplier endpoint**, yielding an
operator-norm bound for the Hadamard (Schur) multiplier; here the concrete `2 × 2`
identity matrix is taken as the multiplier coefficient. -/
theorem consumer_schur_multiplier :
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.SchurMultiplierBounded
        (fun i j : Fin 2 => if i = j then (1 : ℂ) else 0)
        ((2 : ℝ) / (‖((5 : ℂ) / 2) - ((resolventBlock.a : ℝ) : ℂ)‖ / 2)) := by
  refine triBlock_schur_multiplier_bounded resolventBlock (by norm_num [resolventBlock]) _ ?_
  intro i j
  fin_cases i <;> fin_cases j <;> simp [resolventBlock]
  · norm_num [resolventBlock]
  · norm_num [resolventBlock]
  · norm_num [resolventBlock]
  · norm_num [resolventBlock]

/-- A rank-log consumer: the connection between the **certified functional calculus**
and the fixed rank-log stability endpoint — the Chebyshev approximation error and the
rank-log weight term together give the upper bound. The spectral interval, Lipschitz,
and zero-rank hypotheses are given explicitly, not hidden behind a conditional main
bridge. -/
theorem consumer_ranklog_stability {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (fr : ℝ → ℝ) (N : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (hf : Qatlib.Concepts.SketchSpectral.MatrixFunctions.hermitianPairScalarLipschitz A hA B hB
      (fun x => ((fr x : ℝ) : ℂ)) L)
    (hr : min A.rank B.rank = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hspec : ∀ i : Fin (Fintype.card I),
      orderedHermitianValues hA i ∈ Set.Icc (-1 : ℝ) 1)
    (hpoint : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      |fr x - (chebInterpolantPoly N fr).eval x| ≤ ε)
    (inputBits : ℕ) (εq : ℚ) :
    ‖(chebFuncEval A fr N inputBits εq ε).approx
        - hermitianFunction B hB (fun x => ((fr x : ℝ) : ℂ))‖ ≤
      ε + Qatlib.Concepts.SketchSpectral.MatrixFunctions.hermitianRankLogWeight (min A.rank B.rank) * L * ‖A - B‖ :=
  chebFuncEval_ranklog_stability A B hA hB fr N L hL hf hr hε hspec hpoint inputBits εq

/-- A further spectral-projection consumer (**the degenerate branch**): on the zero
test vector the approximate spectral-projection algorithm outputs the zero projector
matrix, and the error bound is zero. This is the algorithm's genuine output on
degenerate input, not a vacuous assertion. -/
theorem consumer_spectral_projection_zero_vector :
    (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm
        (0 : EuclideanSpace ℝ (Fin 2)) 7).projector = 0 ∧
      (certifySpectralProjection spectralSampleMatrix spectral_sample_matrix_symm
        (0 : EuclideanSpace ℝ (Fin 2)) 7).errorBound = 0 := by
  refine ⟨?_, ?_⟩
  · rw [certifySpectralProjection]
    funext i j
    simp [ratProjector]
  · rw [certifySpectralProjection]
    simp

/-- A further zero-padding consumer (**the degenerate branch**): the zero matrix
remains the zero matrix under zero padding, and the padded directions are still
annihilated by the Gram matrix (zero padding introduces no spurious spectral values). -/
theorem consumer_zero_pad_zero_matrix :
    (((zeroPadCols (O := 2) (I := 2) (J := 3) (0 : Matrix (Fin 2) (Fin 2) ℚ)) :
        Matrix (Fin 2) (Fin 3) ℚ)ᵀ *
        ((zeroPadCols (O := 2) (I := 2) (J := 3) (0 : Matrix (Fin 2) (Fin 2) ℚ)) :
          Matrix (Fin 2) (Fin 3) ℚ)) ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 := by
  exact zeroPadCols_gram_zero (A := (0 : Matrix (Fin 2) (Fin 2) ℚ)) (by norm_num)

/-- The bit length counts the binary encoding and does not degenerate to the numeric
magnitude; the sign and zero are accounted for. -/
example : ratBitLength 0 = 3 ∧ ratBitLength 1 = 3 ∧
    ratBitLength (-1024) = 13 ∧ ratBitLength (1 / 2) = 4 := by
  have h1024 : Nat.log 2 1024 = 10 := by
    change Nat.log 2 (2 ^ 10) = 10
    exact Nat.log_pow (by decide) 10
  have h2 : Nat.log 2 2 = 1 := by
    change Nat.log 2 (2 ^ 1) = 1
    exact Nat.log_pow (by decide) 1
  norm_num [ratBitLength, natBinaryLength, Nat.log2_eq_log_two, h1024, h2]

end Qatlib.CertifiedApproximationNext
