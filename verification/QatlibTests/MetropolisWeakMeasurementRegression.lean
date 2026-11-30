/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MetropWeak24.SamplerImpl.EvolutionError
import Qatlib.Papers.MetropWeak24.SamplerImpl.GibbsRounding
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.PreparedRepeat
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.OutputReadout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Weak-measurement Metropolis error bounds

An ordinary module checks the public interfaces on a rounded two-level
spectrum and a qubit reset update. The reset differs from the reference
identity flow on the chosen input and runs for three steps.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.MetropolisWeakMeasurement

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open Qatlib.Papers.MetropWeak24.SamplerImpl
open Qatlib.Papers.MetropWeak24.SamplerImpl

open scoped Matrix.Norms.L2Operator

private def energy (i : Fin 2) : ℝ := if i = 0 then 0 else 3 / 4
private def rounded (i : Fin 2) : ℝ := if i = 0 then 0 else 1 / 2

/-- The upper energy level moves by one quarter while the lower one stays fixed. -/
private theorem rounding_witness :
    (∀ i, rounded i ≤ energy i) ∧ (∀ i, energy i - rounded i ≤ 1 / 4) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [energy, rounded]

example : gibbsWeights energy rounded 1 1 - gibbsWeights energy energy 1 1 ≤
    gibbsWeights energy energy 1 1 * (1 / 2) := by
  convert (gibbs_weights_rounding energy rounded 1 (1 / 4)
    (by norm_num) (by norm_num) rounding_witness.1 rounding_witness.2 1).2 using 1
  norm_num

example : Matrix.traceNorm (spectralWeights 1 (gibbsWeights energy rounded 1) -
    spectralWeights 1 (gibbsWeights energy energy 1)) ≤ 1 / 2 := by
  convert trace_norm_gibbs_rounding 1 energy rounded 1 (1 / 4)
    (by norm_num) (by norm_num) rounding_witness.1 rounding_witness.2 using 1
  norm_num

private def basis (i : Fin 2) : QOp 1 := basisDensity i
private def reset : QuantumChannel 2 2 := resetChannel (1 : Fin 2)

/-- Each computational-basis projection is a qubit density operator. -/
private theorem basis_density (i : Fin 2) : IsDensityOperator (basis i) :=
  ⟨basisDensity_pos i, basisDensity_trace i⟩

/-- The exact flow for the zero generator is the identity channel at every time. -/
private theorem identity_flow (s : ℝ) : (QuantumChannel.id 2).map = superExp (n := 1) 0 s := by
  have hzero : (0 : SuperOp 1).toContinuousLinearMap = 0 := rfl
  have hs : (s : ℂ) • (0 : QOp 1 →L[ℂ] QOp 1) = 0 := by
    apply ContinuousLinearMap.ext
    intro X
    apply Matrix.ext
    intro i j
    change (s : ℂ) * 0 = 0
    exact mul_zero _
  have hexp : (NormedSpace.exp ((s : ℂ) • (0 : SuperOp 1).toContinuousLinearMap) :
      QOp 1 →L[ℂ] QOp 1) = 1 := by
    rw [hzero, hs, NormedSpace.exp_zero]
  exact congrArg ContinuousLinearMap.toLinearMap hexp.symm

/-- A probability-one state reset maps the chosen input to the other basis state. -/
private theorem reset_basis : reset.map (basis 0) = basis 1 := by
  rw [reset, resetChannel_apply, (basis_density 0).2, one_smul]
  rfl

example : reset.map (basis 0) ≠ basis 0 := by
  rw [reset_basis]
  intro h
  have hentry := congrArg (fun X : QOp 1 => X 0 0) h
  norm_num [basis, basisDensity, Qatlib.Foundations.PureStateMath.Reflection.outerProduct,
    Qatlib.Foundations.PureStateMath.Ket] at hentry

/-- Two density operators have unhalved trace distance at most two. -/
private theorem density_distance_le_two {X Y : QOp 1}
    (hX : IsDensityOperator X) (hY : IsDensityOperator Y) : Matrix.traceNorm (X - Y) ≤ 2 := by
  have hnorm {Z : QOp 1} (hZ : IsDensityOperator Z) : Matrix.traceNorm Z = 1 := by
    simpa [hZ.2] using congrArg Complex.re hZ.1.traceNorm_eq_trace
  rw [sub_eq_add_neg]
  exact (Matrix.traceNorm_add_le _ _).trans (by rw [Matrix.traceNorm_neg, hnorm hX, hnorm hY]; norm_num)

/-- Identity evolution satisfies the uniform trace-error tolerance two around the upper basis state. -/
private theorem identity_mixing (t : ℝ) (X : QOp 1) (hX : IsDensityOperator X) :
    Matrix.traceNorm (evolve 0 t X - basis 1) ≤ 2 := by
  rw [evolve, ← identity_flow]
  exact density_distance_le_two hX (basis_density 1)

example : Matrix.traceNorm ((reset.map^[3]) (basis 0) - evolve 0 (3 * 1) (basis 0)) ≤ 3 * 2 := by
  exact trace_norm_iterate_sub_evolve_le reset (QuantumChannel.id 2) (n := 1) 0 1 2
    (identity_flow 1) (fun X hX => density_distance_le_two (reset.preservesDensity hX) hX)
    3 (basis 0) (basis_density 0)

example : Matrix.traceNorm (evolve 0 3 (basis 0) - basis 0) ≤ 0 := by
  simpa [Matrix.traceNorm_zero] using
    trace_norm_evolve_sub_le (n := 1) 0 (basis 0) 3 (by norm_num) (by simp)
      (fun s _ => ⟨QuantumChannel.id 2, identity_flow s⟩)

example : Matrix.traceNorm (basis 1 - basis 0) ≤ 2 := by
  simpa [Matrix.traceNorm_zero] using
    trace_norm_stationary_bias_le (n := 1) 0 (basis 0) (basis 1) 3 2 (by norm_num)
      (by simp) (fun s _ => ⟨QuantumChannel.id 2, identity_flow s⟩) (identity_mixing 3 _ (basis_density 0))

example : Matrix.traceNorm ((reset.map^[3]) (basis 0) - basis 0) ≤ 4 + 6 * Real.exp 4 := by
  have hlocal (X : QOp 1) (hX : IsDensityOperator X) :
      Matrix.traceNorm (reset.map X - (QuantumChannel.id 2).map X) ≤ 2 * Real.exp 4 * 1 ^ 4 := by
    have hexp : 1 ≤ Real.exp 4 := Real.one_le_exp_iff.mpr (by norm_num)
    exact (density_distance_le_two (reset.preservesDensity hX) hX).trans (by nlinarith)
  convert trace_norm_sampler_error_le (n := 1) reset (QuantumChannel.id 2) 0
    (basis 0) (basis 1) 1 2 0 3 (identity_flow _) hlocal (basis_density 0) (by simp)
    (identity_mixing _) (fun s _ => ⟨QuantumChannel.id 2, identity_flow s⟩)
    (by simp [Matrix.traceNorm_zero]) (basis 0) (basis_density 0) using 1
  ring

end QatlibTests.MetropolisWeakMeasurement
