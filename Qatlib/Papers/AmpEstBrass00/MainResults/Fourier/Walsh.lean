/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Fourier.Invariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier or Walsh preparation gives the same counting distribution
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Fourier

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Matrix
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.AmpEstBrass00.MainResults.Readout
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open scoped Matrix.Norms.L2Operator

variable {M : ℕ}


variable {N : ℕ}

/-- The zero columns of both allowed preparations are uniform. -/
theorem preparations (hN : 0 < N) (n : ℕ) :
    preparedAAState (QFTMatrix N) ⟨0,hN⟩ = Uniform (Fin N) ∧
    preparedAAState (HadamardN n) (ZeroStr n) = Uniform (Reg n) := by
  refine ⟨?_,applyGate_hadamardN_ket_zero n⟩
  unfold preparedAAState Uniform
  rw [qftMatrix_ket_zero,Fintype.card_fin]

/-- Multiply the measured amplitude estimate by N. The equality of
events holds with arbitrary predicates on the rescaled output. -/
theorem count_reduction (hN : 0 < N) (hM : 0 < M) (S : Finset (Fin N))
    (E : ℝ → Prop) :
    let a := MeasureProb (preparedAAState (QFTMatrix N) ⟨0,hN⟩) S
    a = (S.card:ℝ) / N ∧
    (∀ z : Fin M, estimate N z - S.card = N * (aeEstimate M z - a)) ∧
    chance (countLaw hN S hM) (fun z => E (estimate N z)) =
      chance (law hM (qftMatrix_unitary hN) ⟨0,hN⟩ S)
        (fun z => E (N * aeEstimate M z)) := by
  intro a
  have he : a = (S.card:ℝ) / N := prepared_qft_mark_mass N hN S
  refine ⟨he,?_,rfl⟩
  intro z
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [he,estimate]
  field_simp

/-- On a power-of-two domain, a bijective relabeling of the marked set
onto the n-bit register preserves each output probability of Count. -/
theorem walsh_count (hM : 0 < M) (n : ℕ) (e : Fin (2^n) ≃ Reg n)
    (S : Finset (Fin (2^n))) :
    let T := S.map e.toEmbedding
    MeasureProb (preparedAAState (HadamardN n) (ZeroStr n)) T =
        (S.card:ℝ) / (2^n:ℕ) ∧
    ∀ z : Fin M, (law hM (hadamardN_unitary n) (ZeroStr n) T).prob z =
      (countLaw (by positivity : 0 < 2^n) S hM).prob z := by
  intro T
  have hn : 0 < 2^n := by positivity
  have he : Fintype.card (Reg n) = 2^n :=
    (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  have ha : MeasureProb (preparedAAState (HadamardN n) (ZeroStr n)) T =
      (S.card:ℝ) / (2^n:ℕ) := by
    rw [(preparations hn n).2,measureProb_uniform,he,show T.card = S.card from Finset.card_map _]
  refine ⟨ha,?_⟩
  intro z
  exact same_labels hM (hadamardN_unitary n) (qftMatrix_unitary hn)
    (ZeroStr n) ⟨0,hn⟩ T S (ha.trans (prepared_qft_mark_mass _ hn S).symm) z

end Qatlib.Papers.AmpEstBrass00.MainResults.Fourier
