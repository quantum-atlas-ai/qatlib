/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CoherentVtaa.VtaaStages.PrefixAmplification

/-!
# Coherent paid stages on a two-coordinate state

The first coordinate stops with amplitude five thirteenths. The second stage applies a
complex unit phase to the still-live coordinate and stops it. The amplified prefix uses
both directions of the stage oracle and a proper success projector.
-/

set_option warningAsError true

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.QlsReadoutSpec.Amplification
open Qatlib.Concepts.CoherentVtaa.VtaaStages

noncomputable section

/-- The first `j` coordinates are stopped. -/
private def cut (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i.val < j.val then 1 else 0

/-- Each coordinate cutoff is an orthogonal projector. -/
private theorem cut_orth (j : Fin 3) : IsOrthogonalProjector (cut j) := by
  constructor
  · change cut j * cut j = cut j
    rw [cut, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp_all
  · change (cut j)ᴴ = cut j
    rw [cut, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    split <;> simp_all

/-- Two stages, with a nontrivial oracle on the remaining live coordinate at the second stage. -/
private def frame : StageFrame (Fin 2) 2 where
  target := cut 1
  targetOrth := cut_orth 1
  stop := cut
  stopNested := by
    refine ⟨cut_orth, ?_⟩
    intro j k hjk
    simp only [cut, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have h : j.val ≤ k.val := hjk
    by_cases hi : i.val < j.val
    · simp [hi, show i.val < k.val by omega]
    · simp [hi]
  targetCommutes := by
    intro j
    simp only [cut, Matrix.diagonal_mul_diagonal, mul_comm]
  base := fun j => Matrix.diagonal fun i => if j = 0 ∨ i = 0 then 1 else Complex.I
  baseUnitary := by
    intro j
    apply diagonal_mem_unitaryGroup
    intro i
    split <;> simp
  baseFixesStop := by
    intro j
    simp only [precedingStop, cut, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases j <;> fin_cases i <;> simp

/-- The normalized input has both branches present. -/
private def input : QState (Fin 2) :=
  fun i => if i = 0 then (5 / 13 : ℝ) else (12 / 13 : ℝ)

/-- The two squared input amplitudes add to one. -/
private theorem input_normalized : Normalized input := by
  norm_num [Normalized, input, Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs]

/-- Conjugating the two diagonal oracle matrices by the target reflection gives the same matrices. -/
private theorem stage_ops :
    frame.stageOp 0 = 1 ∧ frame.stageOp 1 = Matrix.diagonal ![1, Complex.I] := by
  have hround (j : Fin 2) : frame.stageOp j = frame.base j := by
    have hbase : frame.target * frame.base j = frame.base j * frame.target := by
      simp only [frame, cut, Matrix.diagonal_mul_diagonal, mul_comm]
    have hcomm : ReflectionAbout frame.target * frame.base j =
        frame.base j * ReflectionAbout frame.target := by
      simp only [ReflectionAbout, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, one_mul, mul_one, hbase]
    rw [StageFrame.stageOp, hcomm, Matrix.mul_assoc,
      reflectionAbout_mul_self frame.targetOrth, mul_one]
  constructor
  · rw [hround]
    exact Matrix.diagonal_one
  · rw [hround]
    change Matrix.diagonal (fun i : Fin 2 => if (1 : Fin 2) = 0 ∨ i = 0 then 1 else Complex.I) = _
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i <;> simp

/-- The second stage takes the unrotated input and rotates the live coordinate. -/
private theorem second_snapshot :
    (stageSnapshot frame input 1).input = input ∧
    (stageSnapshot frame input 1).output = ![5 / 13, Complex.I * (12 / 13)] := by
  have hin : (stageSnapshot frame input 1).input = input := by
    change frame.stageOp 0 *ᵥ input = input
    rw [stage_ops.1, Matrix.one_mulVec]
  refine ⟨hin, ?_⟩
  change frame.stageOp 1 *ᵥ (stageSnapshot frame input 1).input = _
  rw [hin, stage_ops.2]
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec_diagonal, input]

example : (stageSnapshot frame input 1).stoppedBefore 0 = 5 / 13 ∧
    (stageSnapshot frame input 1).freshlyStopped 1 = Complex.I * (12 / 13) := by
  constructor
  · change (cut 1 *ᵥ (stageSnapshot frame input 1).input) 0 = _
    rw [second_snapshot.1]
    norm_num [cut, Matrix.mulVec_diagonal, input]
  · change ((cut 2 - cut 1) *ᵥ (stageSnapshot frame input 1).output) 1 = _
    rw [second_snapshot.2, cut, cut, Matrix.diagonal_sub]
    simp [Matrix.mulVec_diagonal]

example : (stageSnapshot frame input 1).stoppedAfter =
    (stageSnapshot frame input 1).stoppedBefore + (stageSnapshot frame input 1).freshlyStopped :=
  stage_snapshot_stopped_split frame input 1

example : cut 1 *ᵥ clockState frame.baseOracles (paidPrefix frame 2 (le_refl 2)) input =
    (stageSnapshot frame input 1).stoppedBefore :=
  paid_prefix_retains_history frame input 1

example : wordMatrix frame.baseOracles (compileStage frame 1 true) *ᵥ
    clean 1 (by decide) (stageSnapshot frame input 1).output = clean 1 (by decide) input := by
  rw [← stage_snapshot_executes frame input 1, compile_stage_undo, second_snapshot.1]

example : stageCharge frame 1 false 3 = 8 ∧ stageCharge frame 1 true 3 = 8 :=
  ⟨stage_charge_eq frame 1 false 3, stage_charge_eq frame 1 true 3⟩

example : let w := aaWord (paidPrefix frame 2 (le_refl 2)) input (cut 1) 2
    directionalCalls w 1 false = 3 ∧ directionalCalls w 1 true = 2 ∧
      dyadicSlotCharge w 1 = 10 ∧ gateCount w = 26 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [amplified_prefix_directional_calls]; decide
  · rw [amplified_prefix_directional_calls]; decide
  · exact (amplified_prefix_dyadic_charge frame 2 _ input (cut 1) 2 1).2
  · exact (amplified_prefix_gate_count frame 2 _ input (cut 1) 2).2

example : normVec (cut 1 *ᵥ clockState frame.baseOracles
      (aaWord (paidPrefix frame 2 (le_refl 2)) input (cut 1) 1) input) ^ 2 =
    Real.sin (3 * Real.arcsin (5 / 13)) ^ 2 := by
  have hout : clockState frame.baseOracles (paidPrefix frame 2 (le_refl 2)) input =
      (stageSnapshot frame input 1).output := by
    unfold clockState run
    rw [paid_prefix_clean]
    rfl
  have hamp : normVec (cut 1 *ᵥ clockState frame.baseOracles (paidPrefix frame 2 (le_refl 2))
      input) = 5 / 13 := by
    rw [hout, second_snapshot.2]
    have hsq : normVec (cut 1 *ᵥ (![5 / 13, Complex.I * (12 / 13)])) ^ 2 = (5 / 13 : ℝ) ^ 2 := by
      rw [normVec, norm_toEuclidean_fromVec_sq]
      norm_num [cut, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hangle : Real.arcsin (5 / 13 : ℝ) ≤ Real.pi / 6 := calc
    _ ≤ Real.arcsin (1 / 2) := Real.arcsin_le_arcsin (by norm_num)
    _ = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have hwindow : ((2 * 1 + 1 : ℕ) : ℝ) * Real.arcsin (5 / 13) ≤ Real.pi / 2 := by
    norm_num
    linarith
  have h := amplified_prefix_success frame 2 (le_refl 2) input_normalized (cut_orth 1)
    1 (by norm_num) hamp hwindow
  norm_num at h
  exact h

#print axioms stage_snapshot_stopped_split
#print axioms paid_prefix_retains_history
#print axioms compile_stage_adjoint
#print axioms amplified_prefix_success
#print axioms amplified_prefix_dyadic_charge
#print axioms amplified_prefix_gate_count
