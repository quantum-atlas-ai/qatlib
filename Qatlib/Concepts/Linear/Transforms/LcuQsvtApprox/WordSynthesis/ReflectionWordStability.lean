/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Transforms.QsvtCore.PhaseExistence.SingleQubitSignal
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.Equation16Simu

/-!
# Stability of single-qubit reflection words

The perturbation budget is the sum of complex chord lengths between
corresponding unit phases. It controls the full reflection word in the
Euclidean operator norm on the closed signal interval. Applying the words to
vectors gives a Euclidean error bound, and conjugating an input matrix gives
a trace-norm bound. The estimates concern forward word evaluation.
-/

public section

namespace Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.ReflectionWordStability

open Matrix
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Matrix.Norms.L2Operator

/-- The signal reflection is unitary for every signal in the closed interval. -/
theorem signal_reflection_unitary {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    signalReflection x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hn
  have hH : (signalReflection x)ᴴ = signalReflection x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signalReflection, Matrix.conjTranspose_apply]
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (signalReflection x)ᴴ * signalReflection x = 1
  rw [hH]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [signalReflection, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hs
  · simp [signalReflection, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [signalReflection, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [signalReflection, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hs

/-- A real angle determines a unitary diagonal gate. -/
private theorem angle_gate_unitary (φ : ℝ) :
    zPhaseGate (anglePhase φ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.diagonal_mem_unitary.mpr
  apply Pi.mem_unitary_iff.mpr
  intro i
  have h : star (anglePhase φ) * anglePhase φ = 1 := anglePhase_isPhase φ
  have hu : anglePhase φ ∈ unitary ℂ := ⟨h, (mul_comm _ _).trans h⟩
  fin_cases i
  · exact hu
  · exact Unitary.star_mem hu

/-- A reflection word is unitary on the entire signal interval. -/
theorem reflection_word_unitary (Φ : List ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    reflectionWord x Φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  induction Φ with
  | nil => simp
  | cons φ Φ ih =>
    rw [reflectionWord_cons]
    exact (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem
      ((Matrix.unitaryGroup (Fin 2) ℂ).mul_mem
        (angle_gate_unitary φ) (signal_reflection_unitary hx)) ih

/-- The operator error of a diagonal phase gate is at most the chord length
between its two input phases. -/
private theorem phase_gate_sub_le (z w : ℂ) :
    ‖zPhaseGate z - zPhaseGate w‖ ≤ ‖z - w‖ := by
  simp only [zPhaseGate, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  fin_cases i
  · exact le_rfl
  · change ‖star z - star w‖ ≤ ‖z - w‖
    rw [← star_sub, norm_star]

/-- The operator-norm difference of equal-length reflection words is bounded
uniformly in the signal by the sum of the matched phase chord lengths. -/
theorem reflection_word_opNorm_sub_le (Φ Ψ : List ℝ) (hlen : Φ.length = Ψ.length) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖reflectionWord x Φ - reflectionWord x Ψ‖ ≤
        ((Φ.zipWith (fun φ ψ => ‖anglePhase φ - anglePhase ψ‖) Ψ).sum) := by
  intro x hx
  have hR := l2_norm_unitary_le_one (signal_reflection_unitary hx)
  induction Φ generalizing Ψ with
  | nil =>
    cases Ψ <;> simp_all
  | cons φ Φ ih =>
    cases Ψ with
    | nil => simp at hlen
    | cons ψ Ψ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [reflectionWord_cons, List.zipWith_cons_cons, List.sum_cons]
      have hΦ := l2_norm_unitary_le_one (reflection_word_unitary Φ hx)
      have hψ := l2_norm_unitary_le_one (angle_gate_unitary ψ)
      have hd : ‖zPhaseGate (anglePhase φ) * signalReflection x -
          zPhaseGate (anglePhase ψ) * signalReflection x‖ ≤
            ‖anglePhase φ - anglePhase ψ‖ := by
        rw [← sub_mul]
        apply (norm_mul_le _ _).trans
        simpa only [mul_one] using
          mul_le_mul (phase_gate_sub_le _ _) hR (norm_nonneg _) (norm_nonneg _)
      have hgate : ‖zPhaseGate (anglePhase ψ) * signalReflection x‖ ≤ 1 := by
        apply (norm_mul_le _ _).trans
        simpa only [one_mul] using mul_le_mul hψ hR (norm_nonneg _) zero_le_one
      apply (l2_norm_rect_mul_sub_mul_le _ _ _ _).trans
      have he := ih Ψ hlen
      calc
        _ ≤ ‖anglePhase φ - anglePhase ψ‖ * 1 +
            1 * (Φ.zipWith (fun φ ψ => ‖anglePhase φ - anglePhase ψ‖) Ψ).sum :=
          add_le_add (mul_le_mul hd hΦ (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul hgate he (norm_nonneg _) zero_le_one)
        _ = _ := by rw [mul_one, one_mul]

/-- On a Euclidean input vector, the output difference is at most the phase
budget times the Euclidean norm of the input. -/
theorem reflection_word_euclidean_sub_le (Φ Ψ : List ℝ)
    (hlen : Φ.length = Ψ.length) (v : EuclideanSpace ℂ (Fin 2)) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm
          ((reflectionWord x Φ - reflectionWord x Ψ) *ᵥ
            (EuclideanSpace.equiv (Fin 2) ℂ) v)‖ ≤
        (Φ.zipWith (fun φ ψ => ‖anglePhase φ - anglePhase ψ‖) Ψ).sum * ‖v‖ := by
  intro x hx
  exact (Matrix.l2_opNorm_mulVec _ v).trans
    (mul_le_mul_of_nonneg_right (reflection_word_opNorm_sub_le Φ Ψ hlen x hx) (norm_nonneg v))

/-- Conjugating any input matrix by the perturbed reflection word changes it
by at most twice the phase budget times its trace norm. -/
theorem reflection_word_traceNorm_sub_le (Φ Ψ : List ℝ)
    (hlen : Φ.length = Ψ.length) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Matrix.traceNorm (reflectionWord x Φ * ρ * (reflectionWord x Φ)ᴴ -
          reflectionWord x Ψ * ρ * (reflectionWord x Ψ)ᴴ) ≤
        2 * (Φ.zipWith (fun φ ψ => ‖anglePhase φ - anglePhase ψ‖) Ψ).sum *
          Matrix.traceNorm ρ := by
  intro x hx
  apply (oaa_traceNorm_conjugation_error _ _ _
    (l2_norm_unitary_le_one (reflection_word_unitary Φ hx))
    (l2_norm_unitary_le_one (reflection_word_unitary Ψ hx))).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (reflection_word_opNorm_sub_le Φ Ψ hlen x hx) (by norm_num))
    (Matrix.traceNorm_nonneg _)

end Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.ReflectionWordStability
