/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Solvers.HhlAlgorithms.SinEnvProgram.Theorem1
public import Qatlib.Concepts.Linear.Solvers.HhlAlgorithms.SinEnvProgram.Pipeline
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sine-envelope HHL for a gapped signed spectrum

For the well-conditioned case of [HarrowHassidimLloyd2009], Appendix A,
the sign of the matrix can be applied during preparation and its absolute value divided
by four can be used for phase evolution. The spectral gap remains explicit. The resulting
word retains the sine-envelope resolution guarantee and its query and macro-gate counts.
This oracle model requires the sign operation and magnitude evolution in the given eigenbasis.
-/

@[expose] public section

namespace Qatlib.Papers.LinearSystems09.SinEnvProgram

open Matrix
open Qatlib.Concepts.HhlAlgorithms.SinEnvProgram
open Qatlib.Concepts.HhlAlgorithms.SinEnvProgram.SinEnvelopeHHLConsumers
open Qatlib.Concepts.HhlAlgorithms.SinEnvProgram.Theorem1
open Qatlib.Concepts.HhlErrorBridge.FilterStability
open Qatlib.Concepts.HhlAlgorithms.GridExactHHL
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.InstrumentCore.Measurement

local notation "Ket" => Qatlib.Foundations.PureStateMath.Ket

/-- A rescaled magnitude spectrum in the phase window of the sine-envelope word. -/
noncomputable def magnitudePhase {D : ℕ} (eig : Fin D → ℝ) (i : Fin D) : ℝ :=
  |eig i| / 4

/-- The diagonal sign operation in the eigenbasis, using sign one at zero. -/
noncomputable def spectralSigns {D : ℕ} (eig : Fin D → ℝ) : Operator D :=
  Matrix.diagonal fun i => if eig i < 0 then -1 else 1

/-- The input preparation followed by the sign operation in the physical basis. -/
noncomputable def signedPreparation {D : ℕ} (eig : Fin D → ℝ) (V B : Operator D) :
    Operator D := V * spectralSigns eig * Vᴴ * B

/-- The spectral solution operator of the original signed system. -/
noncomputable def signedInverse {D : ℕ} (eig : Fin D → ℝ) (V : Operator D) : Operator D :=
  V * Matrix.diagonal (fun i => (((eig i)⁻¹ : ℝ) : ℂ)) * Vᴴ

/-- The sign operation, and hence the corrected input preparation, is unitary. -/
theorem signed_preparation_unitary {D : ℕ} (eig : Fin D → ℝ) (V B : Operator D)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    signedPreparation eig V B ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  classical
  have hs : spectralSigns eig ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [spectralSigns, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : eig i < 0 <;> simp [hi]
  exact mul_mem (mul_mem (mul_mem hV hs) (mem_unitaryGroup_adjoint hV)) hB

/-- The spectral reciprocal solves the original signed linear system on a gapped spectrum. -/
theorem signed_inverse_solves {D : ℕ} (eig : Fin D → ℝ) (V : Operator D)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (hn : ∀ i, eig i ≠ 0)
    (b : QState (Fin D)) :
    continuousHHLMatrix eig V *ᵥ (signedInverse eig V *ᵥ b) = b := by
  have h := (conj_diagonal_mul_inv (fun i => (eig i : ℂ))
    (fun i => by exact_mod_cast hn i) V hV).1
  simp only [← Complex.ofReal_inv] at h
  rw [Matrix.mulVec_mulVec]
  change (continuousHHLMatrix eig V * signedInverse eig V) *ᵥ b = b
  rw [continuousHHLMatrix, signedInverse, h, Matrix.one_mulVec]

/-- On the gapped spectrum, the well filter applied after signed preparation has the
direction of the inverse of the original matrix. -/
theorem signed_filter_solution {D : ℕ} (eig : Fin D → ℝ) (V B : Operator D) (j : Fin D)
    (d : ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (heig : ∀ i, 2 * d ≤ magnitudePhase eig i) :
    (V * Matrix.diagonal (fun i => (sinEnvelopeFilterF d (magnitudePhase eig i) : ℂ)) * Vᴴ) *ᵥ
        (signedPreparation eig V B *ᵥ Ket j) =
      ((4 * d : ℝ) : ℂ) • (signedInverse eig V *ᵥ (B *ᵥ Ket j)) := by
  classical
  rw [sin_envelope_ideal_well_output_direction _ V (signedPreparation eig V B) j d heig]
  have hleft : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hcoeff (i : Fin D) :
      ((d / magnitudePhase eig i : ℝ) : ℂ) * (if eig i < 0 then -1 else 1) =
        ((4 * d : ℝ) : ℂ) * (((eig i)⁻¹ : ℝ) : ℂ) := by
    by_cases hi : eig i < 0
    · have hreal : d / magnitudePhase eig i * (-1) = (4 * d) * (eig i)⁻¹ := by
        rw [magnitudePhase, abs_of_neg hi, div_div_eq_mul_div, div_neg, div_eq_mul_inv]
        ring
      simpa [hi, Complex.ofReal_mul] using congrArg Complex.ofReal hreal
    · have hreal : d / magnitudePhase eig i = (4 * d) * (eig i)⁻¹ := by
        rw [magnitudePhase, abs_of_nonneg (le_of_not_gt hi), div_div_eq_mul_div, div_eq_mul_inv]
        ring
      simpa [hi, Complex.ofReal_mul] using congrArg Complex.ofReal hreal
  have hdiag :
      Matrix.diagonal (fun i => ((d / magnitudePhase eig i : ℝ) : ℂ)) * spectralSigns eig =
        ((4 * d : ℝ) : ℂ) • Matrix.diagonal (fun i => (((eig i)⁻¹ : ℝ) : ℂ)) := by
    rw [spectralSigns, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    exact congrArg Matrix.diagonal (funext hcoeff)
  let F := Matrix.diagonal (fun i => ((d / magnitudePhase eig i : ℝ) : ℂ))
  have hm : (V * F * Vᴴ) * signedPreparation eig V B =
      ((4 * d : ℝ) : ℂ) • (signedInverse eig V * B) := by
    calc
      _ = V * (F * spectralSigns eig) * Vᴴ * B := by
        unfold signedPreparation
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, hleft, Matrix.one_mul]
      _ = _ := by
        rw [hdiag]
        simp only [signedInverse, Matrix.mul_smul, Matrix.smul_mul]
  change (V * F * Vᴴ) *ᵥ (signedPreparation eig V B *ᵥ Ket j) = _
  rw [Matrix.mulVec_mulVec, hm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]

/-- Attach the clean phase and Boolean registers and the successful flag to a data state. -/
noncomputable def embedSignedSolution {D : ℕ} (M : ℕ) (hM : 2 ≤ M) (x : QState (Fin D)) :
    QState (Fin M × (Bool × (Fin 3 × Fin D))) :=
  TensorState (Ket (⟨0, by omega⟩ : Fin M))
    (TensorState (Ket false) (TensorState (Ket (1 : Fin 3)) x))

/-- On the gapped signed spectrum, projecting the ideal workspace onto the joint flag event
leaves only the inverse solution with the successful flag and clean work registers. -/
theorem signed_ideal_joint_solution {D : ℕ} (M : ℕ) (hM : 2 ≤ M)
    (eig : Fin D → ℝ) (V B : Operator D) (j : Fin D) (d : ℝ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (heig : ∀ i, 2 * d ≤ magnitudePhase eig i) :
    Collapse (sinEnvelopeHHLIdeal M hM (magnitudePhase eig) V d (signedPreparation eig V B) j)
        (sinEnvelopeJointSet D M) =
      ((4 * d : ℝ) : ℂ) • embedSignedSolution M hM (signedInverse eig V *ᵥ (B *ᵥ Ket j)) := by
  classical
  ext ⟨z, b, s, i⟩
  rw [collapse_apply]
  fin_cases s
  · simp [sinEnvelopeJointSet, embedSignedSolution, TensorState,
      Qatlib.Foundations.PureStateMath.Ket]
  · have h := congrFun (signed_filter_solution eig V B j d hV heig) i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc] at h
    simp [sinEnvelopeJointSet, sinEnvelopeHHLIdeal, embedSignedSolution, TensorState,
      sinEnvelopeHVector, Matrix.mul_assoc]
    rw [h]
    push_cast
    ring
  · have hzero : (fun i : Fin D => sinEnvelopeHVector d (magnitudePhase eig i) 2) = 0 := by
      funext i
      simp [sinEnvelopeHVector, sinEnvelopeFilterG, heig i]
    simp [sinEnvelopeJointSet, sinEnvelopeHHLIdeal, embedSignedSolution, TensorState,
      Qatlib.Foundations.PureStateMath.Ket, hzero]

open scoped BigOperators InnerProductSpace

/-- The real expectation of a bounded observable changes by at most twice its operator norm
times the Euclidean error between states in the closed unit ball. -/
theorem observable_readout_error {I : Type} [Fintype I]
    (O : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)
    (x y : EuclideanSpace ℂ I) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |(⟪x, O x⟫_ℂ).re - (⟪y, O y⟫_ℂ).re| ≤ 2 * ‖O‖ * ‖x - y‖ := by
  have he : ⟪x, O x⟫_ℂ - ⟪y, O y⟫_ℂ =
      ⟪x, O (x - y)⟫_ℂ + ⟪x - y, O y⟫_ℂ := by
    rw [map_sub, inner_sub_right, inner_sub_left]
    ring
  have h₁ : ‖⟪x, O (x - y)⟫_ℂ‖ ≤ ‖O‖ * ‖x - y‖ :=
    (norm_inner_le_norm (𝕜 := ℂ) x (O (x - y))).trans (by
      calc
        ‖x‖ * ‖O (x - y)‖ ≤ ‖O (x - y)‖ := by simpa using
          (mul_le_mul_of_nonneg_right hx (norm_nonneg (O (x - y))))
        _ ≤ _ := O.le_opNorm _)
  have h₂ : ‖⟪x - y, O y⟫_ℂ‖ ≤ ‖O‖ * ‖x - y‖ :=
    (norm_inner_le_norm (𝕜 := ℂ) (x - y) (O y)).trans (by
      have h : ‖O y‖ ≤ ‖O‖ := calc
        _ ≤ ‖O‖ * ‖y‖ := O.le_opNorm y
        _ ≤ ‖O‖ := by
          simpa only [mul_one] using (mul_le_mul_of_nonneg_left hy (norm_nonneg O))
      rw [mul_comm ‖x - y‖]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg (x - y)))
  calc
    _ ≤ ‖⟪x, O x⟫_ℂ - ⟪y, O y⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖⟪x, O (x - y)⟫_ℂ‖ + ‖⟪x - y, O y⟫_ℂ‖ := by rw [he]; exact norm_add_le _ _
    _ ≤ _ := by linarith only [h₁, h₂]

/-- Conditional outputs have Euclidean norm at most one, including the zero branch. -/
private theorem conditional_output_norm_le_one {I : Type} [Fintype I] [DecidableEq I]
    (ψ : QState I) : ‖toEuclidean_fromVec (sinEnvelopeConditionalOutput ψ)‖ ≤ 1 := by
  unfold sinEnvelopeConditionalOutput
  change ‖((Real.sqrt (∑ p, ‖ψ p‖ ^ 2))⁻¹ : ℝ) • toEuclidean_fromVec ψ‖ ≤ 1
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ← norm_toEuclidean_fromVec_sq, Real.sqrt_sq (norm_nonneg _)]
  by_cases hz : ‖toEuclidean_fromVec ψ‖ = 0
  · simp [hz]
  · rw [inv_mul_cancel₀ hz]

/-- For a Hermitian spectrum with magnitudes in `[1/κ, 1]`, the same magnitude-oracle
sine-envelope word has certified query and macro-gate counts and, after joint flag readout,
produces a state close to its ideal inverse-solution direction. The supplied operations are
the exact magnitude evolution and the sign-corrected preparation, counted as macros. -/
theorem signed_sine_envelope_solve_and_cost :
    ∃ C : ℕ, 0 < C ∧
      ∀ {D : ℕ} (M : ℕ) (hM : 2 ≤ M) (eig : Fin D → ℝ) (V B : Operator D) (j : Fin D)
          (κ ε : ℝ),
        V ∈ Matrix.unitaryGroup (Fin D) ℂ → B ∈ Matrix.unitaryGroup (Fin D) ℂ →
        1 ≤ κ → 0 < ε → ε ≤ 1 → (∀ i, 1 / κ ≤ |eig i| ∧ |eig i| ≤ 1) →
        let d := 1 / (8 * κ)
        (C : ℝ) / (d * ε) ≤ (M : ℝ) →
        let β := signedPreparation eig V B
        let U := continuousHHLOracle (magnitudePhase eig) V
        let word := sinEnvelopeHHLWord M hM d β
        let out := sinEnvelopeHHLRun M hM U d β j
        let target := sinEnvelopeHHLIdeal M hM (magnitudePhase eig) V d β j
        let event := sinEnvelopeJointSet D M
        let x := signedInverse eig V *ᵥ (B *ᵥ Ket j)
        WellFormedAdjointCircuit word ∧
          evaluate (sinEnvelopeOracleLift U) word ∈ Matrix.unitaryGroup _ ℂ ∧
          adjointQueryCount word = 2 * (M - 1) ∧ adjointGateCount word = 4 * (M - 1) + 6 ∧
          0 < MeasureProb out event ∧
          ‖toEuclidean_fromVec
            (sinEnvelopeConditionalOutput (PostMeasure out event) -
              sinEnvelopeConditionalOutput (PostMeasure target event))‖ ≤ ε ∧
          Collapse target event = ((4 * d : ℝ) : ℂ) • embedSignedSolution M hM x ∧
          continuousHHLMatrix eig V *ᵥ x = B *ᵥ Ket j ∧
          let a := toEuclidean_fromVec (sinEnvelopeConditionalOutput (PostMeasure out event))
          let b := toEuclidean_fromVec (sinEnvelopeConditionalOutput (PostMeasure target event))
          ∀ O : EuclideanSpace ℂ (Fin M × (Bool × (Fin 3 × Fin D))) →L[ℂ]
              EuclideanSpace ℂ (Fin M × (Bool × (Fin 3 × Fin D))),
            |(⟪a, O a⟫_ℂ).re - (⟪b, O b⟫_ℂ).re| ≤ 2 * ‖O‖ * ε := by
  obtain ⟨C, hC, hpost⟩ := source_A5_joint_postselection
  refine ⟨C, hC, ?_⟩
  intro D M hM eig V B j κ ε hV hB hκ hε hε1 heig d hbudget β U word out target event x
  have hκpos : 0 < κ := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have he (i : Fin D) : 2 * d ≤ magnitudePhase eig i ∧ magnitudePhase eig i ≤ 1 / 4 := by
    have hscale : 2 * d = (1 / κ) / 4 := by
      dsimp [d]
      field_simp
      ring
    rw [hscale, magnitudePhase]
    exact ⟨by linarith [(heig i).1], by linarith [(heig i).2]⟩
  have hβ : β ∈ Matrix.unitaryGroup (Fin D) ℂ := signed_preparation_unitary eig V B hV hB
  have hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    continuous_hhl_oracle_unitary (magnitudePhase eig) V hV
  obtain ⟨hw, hunit, hqueries, hgates⟩ :=
    Qatlib.Concepts.HhlAlgorithms.SinEnvProgram.Pipeline.source_A1_word_legality_and_counts
      D M hM d hd β U hβ hU
  obtain ⟨_, hborn, herror⟩ :=
    hpost D M hM (magnitudePhase eig) V β j d ε hV hβ hd hε hε1
      (fun i => ⟨by linarith [(he i).1], (he i).2⟩) hbudget
  refine ⟨hw, hunit, hqueries, hgates, hborn, herror,
    signed_ideal_joint_solution M hM eig V B j d hV (fun i => (he i).1), ?_, ?_⟩
  · exact signed_inverse_solves eig V hV
      (fun i => abs_pos.mp (lt_of_lt_of_le (one_div_pos.mpr hκpos) (heig i).1)) (B *ᵥ Ket j)
  · intro a b O
    have hobs := observable_readout_error O a b
      (conditional_output_norm_le_one (PostMeasure out event))
      (conditional_output_norm_le_one (PostMeasure target event))
    exact hobs.trans (mul_le_mul_of_nonneg_left herror (by positivity))

end Qatlib.Papers.LinearSystems09.SinEnvProgram
