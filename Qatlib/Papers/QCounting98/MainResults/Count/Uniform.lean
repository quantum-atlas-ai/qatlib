/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Events
public import Qatlib.Papers.AmpEstBrass00.MainResults.Fourier.Walsh

@[expose] public section

/-!
# Uniform phase and search preparations, including both source Walsh transforms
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
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.InstrumentCore.Measurement
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {P : ℕ}

open Qatlib.Concepts.GateVocabulary.GateVocab

/-- A uniform preparation records the actual gate and the input basis label on a grid. -/
structure Preparation (N : ℕ) where
  gate : Matrix (Fin N) (Fin N) ℂ
  index : Fin N
  unitary : gate ∈ Matrix.unitaryGroup (Fin N) ℂ
  prepares : ApplyGate gate (Ket index) = Uniform (Fin N)

/-- On any positive grid a Fourier gate prepares the uniform column. -/
def fourier (N : ℕ) (hN : 0 < N) : Preparation N where
  gate := QFTMatrix N
  index := ⟨0, hN⟩
  unitary := qftMatrix_unitary hN
  prepares := (Qatlib.Papers.AmpEstBrass00.MainResults.Fourier.preparations hN 0).1

/-- The source Walsh matrix on a register indexed by integers. -/
def walsh (n : ℕ) : Preparation (2 ^ n) where
  gate := relabelGate (bitVecEquiv n) (HadamardN n)
  index := 0
  unitary := (relabelGate_mem_unitaryGroup _ _).mpr (hadamardN_unitary n)
  prepares := by
    have he : Ket (0 : Fin (2 ^ n)) = relabelState (bitVecEquiv n) (Ket (ZeroStr n)) := by
      funext i
      simp only [Qatlib.Foundations.PureStateMath.Ket, relabelState, Function.comp_apply,
        Equiv.symm_apply_eq, bitVecEquiv_zeroStr]
    rw [he, applyGate_relabelGate, applyGate_hadamardN_ket_zero]
    funext i
    simp only [relabelState, Function.comp_apply, Uniform, card_reg, Fintype.card_fin]

variable {N : ℕ}

/-- Admitting a uniform preparation implies the grid is nonempty. -/
theorem Preparation.pos (U : Preparation N) : 0 < N :=
  (Nat.zero_le U.index.val).trans_lt U.index.isLt

/-- Count with phase preparation `V` and data preparation `U`. For the source's powers
of two both can be instantiated with `walsh`. -/
def program (V : Preparation P) (U : Preparation N) : Circuit ((Fin N × Bool) × Fin P) :=
  word V.gate U.gate U.index

/-- The clock distribution of that physical execution. -/
def sample (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) : FinDist (Fin P) :=
  clock V.unitary U.unitary V.index U.index F

/-- The physical input, query count and measured distribution are common to every use
of the fixed-grid primitive. -/
theorem program_spec (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) :
    QueryCount (program V U) = P ∧ GateCount (program V U) = 7 * P + 2 ∧
      IsUnitaryCircuit (program V U) ∧
      (∀ z, (sample V U F).prob z = MeasureProb (Run (workspaceBitOracle F) (program V U)
        (Ket ((U.index, false), V.index))) (univ.filter (fun p => p.2 = z))) := by
  obtain ⟨hq, hg, hu⟩ := resources V.pos V.gate U.gate U.index V.unitary U.unitary
  exact ⟨hq, hg, hu, fun _ => rfl⟩

end Qatlib.Papers.QCounting98.MainResults.Count
