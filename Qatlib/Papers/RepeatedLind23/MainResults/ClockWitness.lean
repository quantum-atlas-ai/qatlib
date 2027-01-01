/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ClockCost

@[expose] public section

/-!
# A density operator witnessing the cost of a free qubit

Any finite exponential word that acts on this qubit and an arbitrary
saved environment has error two on the chosen input when its length is
zero. The assertion concerns the exponential-only cost model.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

private theorem raises :
    lindbladSemigroup clock (Real.pi/2) loweringᴴ = -loweringᴴ := by
  have he : lindbladMap clock loweringᴴ = (2 * Complex.I) • loweringᴴ := by
    have h₁ := congrArg Matrix.conjTranspose lowering_left
    have h₂ := congrArg Matrix.conjTranspose lowering_right
    simp only [Matrix.conjTranspose_mul,QubitPauli.pauliZ_conjTranspose,
      Matrix.conjTranspose_neg] at h₁ h₂
    change lindbladApply clock loweringᴴ = _
    simp [lindbladApply, clock, h₁, h₂]
    module
  rw [flow_eigen he, show ((Real.pi/2 : ℝ) : ℂ) * (2 * Complex.I) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  simp

private theorem fixes :
    lindbladSemigroup clock (Real.pi/2) 1 = 1 := by
  have he : lindbladMap clock 1 = (0 : ℂ) • (1 : Operator 2) := by
    change lindbladApply clock 1 = _
    simp [lindbladApply, clock]
  rw [flow_eigen he]
  simp

/-- The state `(I + Y)/2` is sent to `(I − Y)/2`. -/
theorem clock_state :
    IsDensityOperator bath ∧
    (lindbladSemigroup clock (Real.pi/2) bath - bath).traceNorm = 2 := by
  refine ⟨bath_density,?_⟩
  let T := lindbladSemigroupMap clock (Real.pi/2) (by positivity)
  have hi : T 1 = 1 := fixes
  have hu : T lowering = -lowering := clock_lowering
  have hv : T loweringᴴ = -loweringᴴ := raises
  have hy : T pauliY = -pauliY := by
    rw [show pauliY = Complex.I • (loweringᴴ - lowering) by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliY,lowering,Matrix.conjTranspose_apply],map_smul,map_sub,hu,hv]
    module
  have ht : T bath - bath = -pauliY := by
    rw [bath, map_smul, map_add, hi, hy]
    module
  change (T bath - bath).traceNorm = 2
  rw [ht,Matrix.traceNorm_neg,Matrix.traceNorm,QubitPauli.pauliY_conjTranspose,pauliY_sq]
  simp [Matrix.trace]

theorem positive_length {N : ℕ} (B : Operator N) (hb : B.trace = 1)
    (w : List (Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ)) {ε : ℝ} (he : ε < 2)
    (ha : (lindbladSemigroup clock (Real.pi/2) bath - riStepMap w.prod B bath).traceNorm ≤ ε) :
    0 < w.length := by
  cases w with
  | cons => simp
  | nil =>
    have ht : (bath ⊗ₖ B).traceRight = bath := by
      exact (PolymorphicPartialTrace.partialTraceRight_kronecker bath B).trans
        (by rw [hb,one_smul])
    rw [List.prod_nil,riStepMap,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one,
      ht,clock_state.2] at ha
    exact (he.not_ge ha).elim

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
