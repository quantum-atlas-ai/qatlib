/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Grover

@[expose] public section

/-!
# The source sequence W ⊗ A, controlled powers, and a positive final Fourier transform
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Count

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Foundations.PureStateMath.BornBridge

variable {I : Type} [Fintype I] [DecidableEq I] {P : ℕ}

/-- Data and phase preparation occupy a single fixed matrix slot in the word model. -/
def prepare (B : Matrix (Fin P) (Fin P) ℂ) (A : Matrix I I ℂ) :
    Circuit ((I × Bool) × Fin P) :=
  standardAEWord P [.gate (TensorGate B (TensorGate (1 : Matrix Bool Bool ℂ) A))]

/-- The final transform has the positive exponent of p. 7, with no adjoint. -/
def finish (I : Type) (P : ℕ) [DecidableEq I] : Circuit ((I × Bool) × Fin P) :=
  standardAEWord P [.gate (TensorGate (QFTMatrix P) (1 : Matrix (Bool × I) (Bool × I) ℂ))]

/-- The word has no dependence on the input predicate. Its only access is a Boolean oracle. -/
def word (B : Matrix (Fin P) (Fin P) ℂ) (A : Matrix I I ℂ) (j : I) :
    Circuit ((I × Bool) × Fin P) :=
  prepare B A ++ controlledWord P A j ++ finish I P

/-- The prepared state after Step 2, omitting the clean answer bit. -/
def beforeFourier (P : ℕ) (A : Matrix I I ℂ) (j : I) (F : I → Bool) :
    QState (Fin P × I) :=
  ApplyGate (ControlledPowers (preparedAAIterate A j (sourceMarked F)) P)
    (TensorState (Uniform (Fin P)) (preparedAAState A j))

/-- Step 1 starts from a single basis vector, including the clean answer bit. -/
theorem prepare_action (B : Matrix (Fin P) (Fin P) ℂ) (A : Matrix I I ℂ)
    (b : Fin P) (j : I) (F : I → Bool) (hb : ApplyGate B (Ket b) = Uniform (Fin P)) :
    Run (workspaceBitOracle F) (prepare B A) (Ket ((j, false), b)) =
      wired (TensorState (Uniform (Fin P)) (preparedAAState A j)) := by
  have he : Ket ((j, false), b) = relabelState (aeStandardLabels I P)
      (TensorState (Ket b) (TensorState (Ket false) (Ket j))) := by
    funext p
    obtain ⟨⟨i, c⟩, z⟩ := p
    by_cases h : i = j <;> by_cases g : z = b <;> cases c <;>
      simp [Qatlib.Foundations.PureStateMath.Ket, relabelState, TensorState, aeStandardLabels, h, g]
  rw [he, prepare, standardAE_run, run_gate, run_nil, applyGate_tensorGate,
    applyGate_tensorGate, applyGate_one, hb]
  unfold wired
  congr 1
  funext p
  obtain ⟨_, c, _⟩ := p
  cases c <;> simp [phaseFlagEmbed, TensorState, Qatlib.Foundations.PureStateMath.Ket, preparedAAState]

/-- A positive-sign Fourier transform acts on the phase register and preserves the clean bit. -/
theorem finish_action (ψ : QState (Fin P × I)) (F : I → Bool) :
    Run (workspaceBitOracle F) (finish I P) (wired ψ) =
      wired (ApplyGate (TensorGate (QFTMatrix P) (1 : Matrix I I ℂ)) ψ) := by
  rw [finish, wired, standardAE_run, run_gate, run_nil, phaseFlagEmbed_phaseGate]
  rfl

/-- The literal state immediately before optional measurement on p. 8. -/
theorem before_action (B : Matrix (Fin P) (Fin P) ℂ) (A : Matrix I I ℂ)
    (b : Fin P) (j : I) (F : I → Bool) (hb : ApplyGate B (Ket b) = Uniform (Fin P)) :
    Run (workspaceBitOracle F) (prepare B A ++ controlledWord P A j) (Ket ((j, false), b)) =
      wired (beforeFourier P A j F) := by
  rw [run_append, prepare_action B A b j F hb, controlled_action]
  rfl

/-- Step 4 of the program with the optional measurement skipped. -/
theorem run_word (B : Matrix (Fin P) (Fin P) ℂ) (A : Matrix I I ℂ)
    (b : Fin P) (j : I) (F : I → Bool) (hb : ApplyGate B (Ket b) = Uniform (Fin P)) :
    Run (workspaceBitOracle F) (word B A j) (Ket ((j, false), b)) =
      wired (ApplyGate (TensorGate (QFTMatrix P) (1 : Matrix I I ℂ)) (beforeFourier P A j F)) := by
  rw [word, run_append, before_action B A b j F hb, finish_action]

end Qatlib.Papers.QCounting98.MainResults.Count
