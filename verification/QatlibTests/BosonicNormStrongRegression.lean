/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CompressedQuery.BosonicNorm.GradedLeakage
import Qatlib.Concepts.CompressedQuery.BosonicNorm.PositionReadout
import Qatlib.Concepts.CompressedQuery.BosonicNorm.StrongOracleReadout
import Mathlib.Tactic.Linarith

/-!
# Bosonic norm and Strong-law consumer

Checks a transfer between two nonempty grades, the Fock-space norm with distinct output
modes, and a fixed classical witness running a literal query under the Strong distribution.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.CompressedQuery.BosonicNorm
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QmaCompleteness.WitnessSampler

noncomputable section

namespace QatlibTests.BosonicNormStrongRegression

private def grade (b : Bool) : ℕ := if b then 1 else 0

private def step : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = !j then 1 / 2 else 0

/-- The step exchanges the two grades with amplitude one half. -/
private theorem step_norm_le : ‖step‖ ≤ 1 / 2 := by
  have hgram : step.conjTranspose * step = (1 / 4 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext i j
    cases i <;> cases j <;>
      norm_num [step, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, map_ofNat]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self step
  rw [hgram, norm_smul] at h
  have h1 : ‖(1 : Matrix Bool Bool ℂ)‖ ≤ 1 := by simp
  have hc : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num [norm_div]
  rw [hc] at h
  nlinarith [norm_nonneg step]

/-- An actual nonzero transition connects the two grades, and the two-step tail bound
specializes to the predicted binomial coefficient. -/
example :
    (gradeTail grade 0 * step * gradeProjector grade 0) true false = (1 / 2 : ℂ) ∧
    ‖gradeTail grade 0 * queryProduct (fun _ => step) 2 * gradeProjector grade 0‖ ≤ 1 := by
  constructor
  · norm_num [gradeTail, gradeProjector, grade, step, Matrix.mul_apply, Fintype.sum_bool,
      Matrix.diagonal_apply]
  · have hstep : ∀ a b, ‖gradeTail grade (a + b) * step * gradeProjector grade a‖ ≤
        (1 / 2 : ℝ) ^ (b + 1) := by
      intro a b
      by_cases h : a + b = 0
      · have hb : b = 0 := by omega
        subst b
        have hleft : ‖gradeTail grade (a + 0) * step‖ ≤ 1 / 2 :=
          (norm_mul_le _ _).trans (by
            simpa using mul_le_mul (gradeTail_norm_le grade _) step_norm_le (norm_nonneg _) zero_le_one)
        simpa only [Nat.zero_add, pow_one] using
          (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
            (gradeProjector_norm_le grade a) |>.trans hleft)
      · have hzero : gradeTail grade (a + b) = 0 := by
          have hge : 1 ≤ a + b := by omega
          unfold gradeTail
          have hf : (fun x => if a + b < grade x then (1 : ℂ) else 0) = fun _ => 0 := by
            funext x
            cases x <;> simp [grade, not_lt_of_ge hge]
          rw [hf, Matrix.diagonal_zero]
        rw [hzero, zero_mul, zero_mul, norm_zero]
        positivity
    have h := queryProduct_tail_norm_le grade (fun _ => step) (1 / 2) (by norm_num)
      (fun _ => step_norm_le.trans (by norm_num)) (fun _ => hstep) 1 0
    norm_num [Nat.choose] at h
    exact h

/-- The four-mode, two-particle source is normalized and admits a two-guess readout bound. -/
example : Normalized (positionSourceState 4 2) ∧ ‖controlledNumberSandwich 2 2 2 1 0‖ ≤ 4 :=
  ⟨positionSourceState_normalized (by decide) 2,
    by simpa only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      controlledNumberSandwich_norm_le_particles 2 2 2 1 0⟩

private def workspaceKet (w : Reg 1) : QState (ForrSpace 2 Bool) :=
  Ket ((fun _ => false, true), ((fun _ => true, true), w 0))

private def oracleWord : TOCircuit (ForrSpace 2 Bool) := [.queryU]

/-- A real query appears in the word, and the Strong-law success probability for each fixed
one-bit witness is bounded by one quarter. -/
example (w : Reg 1) :
    TOQueryCountU oracleWord = 1 ∧
    MeasureProb (strongJointRun (ℓ := 1) 1 oracleWord (workspaceKet w))
      (strongJointEvent (strongSampleAccept (v := 1) fun a _ => a.1.1)) ≤ 1 / 4 := by
  refine ⟨rfl, ?_⟩
  have hC : IsUnitaryTOCircuit oracleWord := by
    intro A hA
    simp [oracleWord] at hA
  have h := strong_sampler_le_particle_density (ℓ := 1) (0 : Fin 1) 1 zero_le_one
    oracleWord hC rfl (workspaceKet w) (normalized_ket _) (fun a _ => a.1.1)
  norm_num [Reg, Fintype.card_fun] at h ⊢
  exact h

#print axioms queryProduct_tail_norm_le
#print axioms queryProduct_readout_norm_le
#print axioms quasiEven_readout_of_uniform_block
#print axioms controlledNumberSandwich_norm_le_particles
#print axioms positionSourceState_occupied
#print axioms strongJointRun_traceNorm
#print axioms strongJointRun_partialTrace
#print axioms strong_sampler_le_particle_density

end QatlibTests.BosonicNormStrongRegression
