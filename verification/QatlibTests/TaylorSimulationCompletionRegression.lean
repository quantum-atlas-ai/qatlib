/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.RandCompile.ChannelBudget.TaylorSimulation
public import Qatlib.Papers.TrotterError19.MainResults.TrotterSourceContinuation
public import QatlibTests.TaylorSimulationCompletionCoreRegression

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open QatlibTests.TaylorSimulationCompletionCoreRegression.TaylorSimulationCompletionRegression
open QatlibTests.TaylorSimulationCompletionCoreRegression
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterCommutatorCoreDefs
open Qatlib.Concepts.RiskEstimation.PopulationGap
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.CoherentSim.TaylorEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Papers.TrotterError19.MainResults

/-! Strict construction consumers of the Taylor simulation construction.
This module preserves the regression consumers and their retained imports.

The complete model, statements, proofs and actual consumers are pending.
Import wiring is not mathematical completion evidence.

The strict consumers of the effective time-dependent (source Eq. 28) program
live in the core regression module that this file retains and imports: they
exercise the actual coefficient definitions and phase diagonal, repeated-time
bookkeeping, noncanonical zero coefficients, syntactic query/macro counts, and
a ceiling grid-budget inequality. PREPARE normalization, full-word legality,
its actual compressed corner, Eq. (28) cube transport and evolution error
remain open there; those tests do not execute a verified physical Taylor
program.

The consumers below exercise the
Eq. (28) *cube program* of
`Qatlib.Concepts.RandCompile.ChannelBudget.TaylorSimulation`:
the grid and term masses of the discretized Hamiltonian are computed, the
repeated-time cube coefficient mass of order `2` is evaluated, the total `l1`
mass of the coefficient family is shown to be exactly `2`, the PREPARE
amplitudes are shown to be normalised, the compressed corner is checked on a
concrete word, and the two program macros are shown to be unitaries.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace QatlibTests.TaylorSimulationCompletionRegression

open Matrix
open Classical
open scoped BigOperators

/-! ## The demo instance of the Eq. (28) cube program -/

/-- The demo's time-dependent term coefficients: the first term is constant, the
second one grows with the evolution time. -/
noncomputable def cubeDemoCoeff : ℝ → Fin 2 → ℝ
  | _, 0 => 1
  | t, 1 => t

/-- The demo's evolution time. -/
noncomputable def cubeDemoTau : ℝ := 1 / 4

/-- The demo's grid node `j` sits at the time `j/8`. -/
example : gridTime cubeDemoTau 2 ⟨0, by norm_num⟩ = 0 ∧
    gridTime cubeDemoTau 2 ⟨1, by norm_num⟩ = 1 / 8 := by
  constructor <;> norm_num [cubeDemoTau, gridTime]

/-! ## The grid and term masses of the discretized Hamiltonian -/

/-- The `l1` mass of the demo's Hamiltonian at the first grid node is `1`: the
first term coefficient is `1` and the second one is `0` at time `0`. -/
example : cubeNodeMass cubeDemoCoeff cubeDemoTau 2 ⟨0, by norm_num⟩ = 1 := by
  norm_num [cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime]

/-- The `l1` mass of the demo's Hamiltonian at the second grid node is `9/8`: the
first term coefficient is `1` and the second one is the time `1/8`. -/
example : cubeNodeMass cubeDemoCoeff cubeDemoTau 2 ⟨1, by norm_num⟩ = 9 / 8 := by
  norm_num [cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime]

/-- The total `l1` mass of the demo's discretized Hamiltonian is `17/8`. -/
example : cubeLambda cubeDemoCoeff cubeDemoTau 2 = 17 / 8 := by
  norm_num [cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime]

/-- The grid-scaled mass `Λ/M` of the demo is `17/16`. -/
example : cubeScale cubeDemoCoeff cubeDemoTau 2 = 17 / 16 := by
  norm_num [cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime]

/-- The demo is in the source's regime `|τ|·Λ/M ≤ 1/2`: the product is `17/64`. -/
example : |cubeDemoTau| * cubeScale cubeDemoCoeff cubeDemoTau 2 = 17 / 64 ∧
    17 / 64 ≤ 1 / 2 := by
  constructor <;>
    norm_num [cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime]

/-! ## The repeated-time cube coefficient mass -/

/-- **The repeated-time cube coefficient mass.**  The `l1` mass of the whole
Eq. (28) coefficient family of order `2` — over all `2²·2² = 16` ordered words
of grid-time/term pairs — is the second power of the grid-scaled mass divided
by `2!`, namely `289/8192`.

This is the *repeated*-node content: the word register runs over the full cube
of grid-time/term pairs, so a grid index that occurs twice contributes twice. -/
example : (∑ u : Fin 2 → (Fin 2 × Fin 2),
      ‖cubeCoeff cubeDemoCoeff cubeDemoTau 2 2 (Sum.inl ⟨⟨2, by norm_num⟩, u⟩)‖)
    = 289 / 8192 := by
  rw [cubeOrderMass_eq cubeDemoCoeff cubeDemoTau 2 2 (by norm_num) ⟨2, by norm_num⟩]
  norm_num [cubeOrderMass, cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau,
    gridTime]

/-- The per-order masses of the demo are `1`, `17/64` and `289/8192`. -/
example : cubeOrderMass cubeDemoCoeff cubeDemoTau 2 0 = 1 ∧
    cubeOrderMass cubeDemoCoeff cubeDemoTau 2 1 = 17 / 64 ∧
    cubeOrderMass cubeDemoCoeff cubeDemoTau 2 2 = 289 / 8192 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [cubeOrderMass, cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau,
      gridTime]

/-- The truncated cube sum `s0` of the demo is `10657/8192`. -/
example : cubeS0 cubeDemoCoeff cubeDemoTau 2 2 = 10657 / 8192 := by
  norm_num [cubeS0, cubeOrderMass, cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff,
    cubeDemoTau, gridTime]

/-- The truncated cube sum `s0` of the demo is below the bound `2 - 2⁻ᴷ = 7/4` of
the source's regime. -/
example : cubeS0 cubeDemoCoeff cubeDemoTau 2 2 ≤ 7 / 4 := by
  have h := cubeS0_le_two cubeDemoCoeff cubeDemoTau 2 2
    (by norm_num [cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime])
    (by norm_num [cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime])
  calc cubeS0 cubeDemoCoeff cubeDemoTau 2 2 = 10657 / 8192 := by
        norm_num [cubeS0, cubeOrderMass, cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff,
          cubeDemoTau, gridTime]
    _ ≤ 2 - (1 / 2 : ℝ) ^ 2 := by
        norm_num [cubeS0, cubeOrderMass, cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff,
          cubeDemoTau, gridTime] at h
        linarith
    _ = 7 / 4 := by norm_num

/-- The mass of a *single* Eq. (28) word with a repeated grid node is the Taylor
weight `|τ|²/2!` times the two grid-scaled term masses: the two slots of the
word sit on the same grid node, and the node is counted twice. -/
example : ‖cubeCoeff cubeDemoCoeff cubeDemoTau 2 2
      (Sum.inl ⟨⟨2, by norm_num⟩, fun a => (1, if a = 0 then 0 else 1)⟩)‖
    = 1 / 1024 := by
  rw [cubeCoeff_norm_inl]
  have hprod : (∏ a : Fin 2,
        |cubeDemoCoeff (gridTime cubeDemoTau 2 (1 : Fin 2)) (if a = 0 then 0 else 1)|) = 1 / 8 := by
    norm_num [Fin.prod_univ_two, cubeDemoCoeff, cubeDemoTau, gridTime]
  rw [hprod]
  norm_num [cubeDemoTau, gridTime]

/-- The mass of the same word with *distinct* grid nodes is different: the
product of the two grid-scaled term masses is not the square of one node's
mass, so a repeated node is genuinely counted with its multiplicity. -/
example : ‖cubeCoeff cubeDemoCoeff cubeDemoTau 2 2
      (Sum.inl ⟨⟨2, by norm_num⟩, fun a => (if a = 0 then 0 else 1, 0)⟩)‖
    = 1 / 128 := by
  rw [cubeCoeff_norm_inl]
  have hprod : (∏ a : Fin 2,
        |cubeDemoCoeff (gridTime cubeDemoTau 2 (if a = 0 then 0 else 1)) 0|) = 1 := by
    norm_num [Fin.prod_univ_two, cubeDemoCoeff, cubeDemoTau, gridTime]
  rw [hprod]
  norm_num [cubeDemoTau, gridTime]

/-! ## The total mass, the PREPARE normalisation and the compressed corner -/

/-- **The total `l1` mass of the demo's Eq. (28) coefficient family is exactly
`2`**: the real words carry `s0 = 10657/8192` and the two cancelling scale-two
padding labels carry the rest. -/
example : ∑ x, ‖cubeCoeff cubeDemoCoeff cubeDemoTau 2 2 x‖ = 2 := by
  rw [cube_total_mass_eq_two cubeDemoCoeff cubeDemoTau 2 2 (by norm_num)
    (by norm_num [cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime])
    (by norm_num [cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime])]

/-- **The PREPARE normalisation of the demo**: the squared amplitudes of the
whole coefficient family sum to `1`. -/
example : ∑ x, (cubeAmplitude cubeDemoCoeff cubeDemoTau 2 2 x) ^ 2 = 1 := by
  rw [cube_amplitude_sq_sum cubeDemoCoeff cubeDemoTau 2 2 (by norm_num)
    (by norm_num [cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime])
    (by norm_num [cubeScale, cubeLambda, cubeNodeMass, cubeDemoCoeff, cubeDemoTau, gridTime])]

/-- The concrete coefficient of the demo's two-slot word on the first grid node
is `-1/128`: the Taylor weight `(-iτ)²/2!` times the two grid-scaled term
coefficients `1/2` each. -/
example : cubeCoeff cubeDemoCoeff cubeDemoTau 2 2
      (Sum.inl ⟨⟨2, by norm_num⟩, fun _ => (0, 0)⟩) = -1 / 128 := by
  rw [cubeCoeff]
  norm_num [cubeDemoCoeff, cubeDemoTau, gridTime, pow_two]
  ring_nf
  rw [Complex.I_sq]
  norm_num

/-- **The compressed corner on a concrete word**: the Eq. (28) coefficient of the
demo's word is exactly reconstructed by the PREPARE amplitude and the
coefficient phase diagonal. -/
example : ∀ x : CubeLabel (Fin 2) 2 2,
    cubeCoeff cubeDemoCoeff cubeDemoTau 2 2 x =
      2 * (cubeAmplitude cubeDemoCoeff cubeDemoTau 2 2 x) ^ 2 *
        coefficientPhase (cubeCoeff cubeDemoCoeff cubeDemoTau 2 2 x) := by
  intro x
  exact cubeCoeff_split cubeDemoCoeff cubeDemoTau 2 2 x

/-- The coefficient phase diagonal of the demo's concrete word is the half turn
`-1`: the word's coefficient is the negative real number `-1/128`. -/
example : coefficientPhase (cubeCoeff cubeDemoCoeff cubeDemoTau 2 2
      (Sum.inl ⟨⟨2, by norm_num⟩, fun _ => (0, 0)⟩)) = -1 := by
  rw [cubeCoeff]
  norm_num [cubeDemoCoeff, cubeDemoTau, gridTime, pow_two]
  ring_nf
  rw [Complex.I_sq]
  norm_num
  rw [coefficientPhase, ite_eq_right (by norm_num)]
  norm_num

-- The unitarity of the two program macros of the demo is proved in the
-- implementation half as `cubePrepare_unitary` and `cubePhaseGate_unitary`
-- (in the form `∈ Matrix.unitaryGroup`), together with the instance-free
-- corollaries `cubePrepare_star_mul_one` and `cubePhaseGate_star_mul_one`.
-- Those corollaries are not restated here: the `one` of the cube word register
-- carries the `DecidableEq` instance of the register, and restating it in this
-- module would fix a *different* instance than the implementation half uses.

/-! ## The parallel geometry of the source's finite-range Hamiltonian -/

/-- The demo's finite-range family: two terms acting on two disjoint pairs of
sites of a four-site system. -/
def cubeDemoSupport : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

/-- The two demo supports are disjoint: no site is acted on by both terms. -/
example : ∀ i j : Fin 2, i ≠ j → Disjoint (cubeDemoSupport i) (cubeDemoSupport j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [cubeDemoSupport] <;> omega

/-- **The one-layer parallel schedule of the demo's disjoint family**: the whole
family is scheduled in one parallel layer, so the depth of the source's
finite-range geometry is `1` for such a family. -/
example : IsParallelSchedule cubeDemoSupport (fun _ => (0 : Fin 1)) :=
  clause52_disjoint_single_layer cubeDemoSupport (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cubeDemoSupport] <;> omega)

/-! ## The retained helpers of the construction -/

/-- A retained helper of the construction, consumed:
the canonical branch of the source's Eq. (28) coefficient. -/
theorem cube_complete_canonical :
    ∀ (h : ℝ → Fin 2 → ℝ) (τ : ℝ) (M K : ℕ) {l : Fin (K + 1)}
      {letters : Fin l.val → (Fin M × Fin 2)}, timeCanonical letters →
        timeCoeff h τ M K (Sum.inl ⟨l, letters⟩) =
          taylorWordCoefficient (timeScale h τ M) τ ⟨l, letters⟩ *
            ((timeMultiplicity l.val M (wordTimeCount letters) : ℝ)) := by
  exact (clause45_complete (J := Fin 2) (I := Fin 2)).1

/-- Another retained helper of the construction, consumed:
the source's effective grid budget. -/
theorem cube_complete_effective_grid :
    ∀ (Λ L τ ε : ℝ), 0 < ε → 0 ≤ Λ → 0 ≤ L → 0 ≤ τ →
      (2 * Λ ^ 2 + L) * τ ^ 2 / (effectiveTimeGrid Λ L τ ε : ℝ) ≤ ε := by
  exact (clause45_complete (J := Fin 2) (I := Fin 2)).2.2.2.2.2.2.2

end QatlibTests.TaylorSimulationCompletionRegression
