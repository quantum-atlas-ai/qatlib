/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.PhaseEstimation
public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.NoWorkTwoLevelSynthesis

/-!
# Symmetric product simulation and two-level preparation circuits

[TrotterSuzuki14], Eqs. (9)–(10) and the sparse-state preparation section.
The simulator runs a forward half-step word and then its reverse, and uses
the resulting unitary for phase estimation. The preparation interface
locally compiles a supplied legal two-level reduction. Its local gates are
charged in the library's single-wire and CNOT model.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki14.SymmetricCircuits

open Matrix
open scoped Matrix
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual half steps, ordered as they are applied to the state. -/
def halfSteps (dt : ℝ) (terms : List (Matrix I I ℂ)) : List (Matrix I I ℂ) :=
  terms.map fun H => HamiltonianEvolution H (dt / 2)

/-- A second-order step applies the half-step sequence in both orders. -/
def symmetricWord (dt : ℝ) (terms : List (Matrix I I ℂ)) : Circuit I :=
  let steps := halfSteps dt terms
  (steps ++ steps.reverse).map Step.gate

/-- The symmetric propagator as a matrix product in the source order. -/
def symmetricStep (dt : ℝ) (terms : List (Matrix I I ℂ)) : Matrix I I ℂ :=
  let steps := halfSteps dt terms
  steps.prod * steps.reverse.prod

/-- Executing an ordered list of matrices applies their product in reverse chronological order. -/
private theorem run_matrix_word (gates : List (Matrix I I ℂ)) (ψ : QState I) :
    Run 1 (gates.map Step.gate) ψ = ApplyGate gates.reverse.prod ψ := by
  induction gates generalizing ψ with
  | nil => simp [applyGate_one]
  | cons U gates ih => simp [ih, List.reverse_cons, List.prod_append, applyGate_mul]

/-- The actual palindrome implements the symmetric propagator of Eq. (9). -/
theorem run_symmetric_step (dt : ℝ) (terms : List (Matrix I I ℂ)) (ψ : QState I) :
    Run 1 (symmetricWord dt terms) ψ = ApplyGate (symmetricStep dt terms) ψ := by
  unfold symmetricWord symmetricStep
  rw [run_matrix_word, List.reverse_append, List.reverse_reverse, List.prod_append]

/-- Repetition gives exactly the stated Trotterized matrix power. -/
theorem run_symmetric_repetition (dt : ℝ) (terms : List (Matrix I I ℂ))
    (steps : ℕ) (ψ : QState I) :
    Run 1 (RepeatCircuit (symmetricWord dt terms) steps) ψ =
      ApplyGate (symmetricStep dt terms ^ steps) ψ := by
  induction steps generalizing ψ with
  | zero => simp [RepeatCircuit, applyGate_one]
  | succ steps ih =>
    simp [RepeatCircuit, run_append, ih, run_symmetric_step, pow_succ, applyGate_mul]

/-- Phase estimation uses controlled powers of the actual symmetric product formula. -/
def phaseReadoutWord (bits : ℕ) (U : Matrix I I ℂ) : Circuit (Fin (2 ^ bits) × I) :=
  [Step.gate (ControlledPowers U (2 ^ bits)),
    Step.gate (TensorGate (QFTMatrix (2 ^ bits))ᴴ (1 : Matrix I I ℂ))]

/-- On an eigenstate of the symmetric product with a grid phase, the phase register gives its
label with probability one. -/
theorem symmetric_grid_readout (dt : ℝ) (terms : List (Matrix I I ℂ))
    (steps bits : ℕ) {ψ : QState I} (hψ : Normalized ψ) (j : Fin (2 ^ bits))
    (heigen : (symmetricStep dt terms ^ steps) *ᵥ ψ =
      primRoot (2 ^ bits) ^ (j.val : ℤ) • ψ) :
    MeasureProb
      (Run 1 (phaseReadoutWord bits (symmetricStep dt terms ^ steps))
        (TensorState (fun _ : Fin (2 ^ bits) => (Real.sqrt ((2 ^ bits : ℕ) : ℝ) : ℂ)⁻¹) ψ))
      ({j} ×ˢ (Finset.univ : Finset I)) = 1 := by
  have hM : 0 < 2 ^ bits := by positivity
  simpa only [phaseReadoutWord, run_gate, run_nil, ApplyGate] using
    (qpe_exact_readout hM hψ j heigen).2

/-- Any chosen distinct occupations and unitary two-level block admit an actual query-free
local implementation of that block, with all other occupations left outside the pair. -/
theorem cisd_pair_implementation (n : ℕ) (hn : 1 ≤ n) (a b : Reg n) (hab : a ≠ b)
    (B : Matrix Bool Bool ℂ) (hB : B ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ gs : List (ReflectionGate n), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      ∀ ψ : QState (Reg n),
        Run 1 (reflectionCompile gs) ψ = twoLevelMatrix (.pair a b B) *ᵥ ψ := by
  obtain ⟨gs, hgs, _, hq, _, hrun⟩ :=
    known_two_level_no_work_local_implementation n hn (.pair a b B) ⟨hab, hB⟩
  exact ⟨gs, hgs, hq, hrun⟩

end Qatlib.Papers.TrotterSuzuki14.SymmetricCircuits
