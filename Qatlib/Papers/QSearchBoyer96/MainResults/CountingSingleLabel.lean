/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.LocalAmplitudeEstimation
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.CyclicPeriodSampling

@[expose] public section

/-!
# Counting with one Fourier label

[BoyerEtAl1998], Section 5 of [the 1996 preprint](https://arxiv.org/abs/quant-ph/9605034v1),
allows a power-of-two register size. When the register has one label, the only
controlled power is zero. Both Fourier instructions act as the identity,
and early observation of any data outcome leaves a deterministic count label.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QSearchBoyer96.MainResults

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

/-- The source Fourier matrix on the single counter label is exactly the identity. -/
theorem source_counting_one_fourier : QFTMatrix 1 = 1 := by
  ext x y
  have hx : x = 0 := Subsingleton.elim _ _
  have hy : y = 0 := Subsingleton.elim _ _
  subst x
  subst y
  simp [qftMatrix_apply]

/-- At one label the original counting word consists of data preparation and
the two identity Fourier instructions. -/
theorem source_counting_one_word (N : ℕ) (hN : 0 < N) :
    countedAECircuit 1 (QFTMatrix N) (⟨0, hN⟩ : Fin N) =
      [Step.gate (TensorGate (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (TensorGate (1 : Matrix Bool Bool ℂ) (QFTMatrix N))), Step.gate 1, Step.gate 1] := by
  have hn : localAEFlagWord 1 (QFTMatrix N) (⟨0, hN⟩ : Fin N) = [] := by
    simp [localAEFlagWord, aeFlagAccessWord, phaseThresholdLoop]
  rw [countedAECircuit_split, hn, source_counting_one_fourier, Matrix.conjTranspose_one,
    tensorGate_one]
  rfl

/-- The initialized state for a one-label run of the counted circuit. -/
noncomputable def singleLabelCountingInput (N : ℕ) (hN : 0 < N) : QState (Fin 1 × (Bool × Fin N)) :=
  TensorState (Ket (0 : Fin 1)) (TensorState (Ket false) (Ket (⟨0, hN⟩ : Fin N)))

/-- The actual one-label circuit prefix ends just before its last Fourier instruction. -/
noncomputable def singleLabelCountingPrefix (N : ℕ) (hN : 0 < N) (S : Finset (Fin N)) :
    QState (Fin 1 × (Bool × Fin N)) :=
  Run (aeControlledGate 1 (preparedMark S))
    (countedAECircuit 1 (QFTMatrix N) (⟨0, hN⟩ : Fin N)).dropLast (singleLabelCountingInput N hN)

/-- The actual one-label prefix leaves the data register uniform and the other two
registers at their initialized basis states. -/
theorem source_counting_one_prefix (N : ℕ) (hN : 0 < N) (S : Finset (Fin N)) :
    singleLabelCountingPrefix N hN S =
      TensorState (Ket (0 : Fin 1)) (TensorState (Ket false) (Uniform (Fin N))) := by
  rw [singleLabelCountingPrefix, source_counting_one_word N hN]
  change ApplyGate _ (ApplyGate
    (TensorGate (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (TensorGate (1 : Matrix Bool Bool ℂ) (QFTMatrix N))) (singleLabelCountingInput N hN)) = _
  rw [applyGate_one]
  unfold singleLabelCountingInput
  rw [applyGate_tensorGate, applyGate_one, applyGate_tensorGate, applyGate_one,
    applyGate_qftMatrix_ket_zero N hN]

/-- The full counted word makes zero oracle calls and reads the only count
label with probability one. -/
theorem source_counting_one_readout (N : ℕ) (hN : 0 < N) (S : Finset (Fin N)) :
    QueryCount (countedAECircuit 1 (QFTMatrix N) (⟨0, hN⟩ : Fin N)) = 0 ∧
    MeasureProb (Run (aeControlledGate 1 (preparedMark S))
      (countedAECircuit 1 (QFTMatrix N) (⟨0, hN⟩ : Fin N)) (singleLabelCountingInput N hN))
      (Finset.univ.filter fun p => p.1 = 0) = 1 := by
  have hfull : Run (aeControlledGate 1 (preparedMark S))
      (countedAECircuit 1 (QFTMatrix N) (⟨0, hN⟩ : Fin N)) (singleLabelCountingInput N hN) =
        singleLabelCountingPrefix N hN S := by
    rw [singleLabelCountingPrefix, source_counting_one_word N hN]
    change ApplyGate 1 (ApplyGate 1 _) = ApplyGate 1 _
    simp only [applyGate_one]
  refine ⟨by rw [source_counting_one_word N hN]; rfl, ?_⟩
  rw [hfull, source_counting_one_prefix]
  rw [show (Finset.univ.filter (fun p : Fin 1 × (Bool × Fin N) => p.1 = 0)) = Finset.univ by
    ext p
    simp [Subsingleton.elim p.1 (0 : Fin 1)]]
  exact measureProb_univ (normalized_tensorState (normalized_ket _)
    (normalized_tensorState (normalized_ket _) (normalized_uniform (by simpa using hN))))

/-- Every early data outcome has probability `1/N`, and the following
Fourier readout still produces the only counter label with probability one. -/
theorem source_counting_one_data_first (N : ℕ) (hN : 0 < N) (S : Finset (Fin N)) (i : Fin N) :
    let event : Finset (Fin 1 × (Bool × Fin N)) := Finset.univ ×ˢ (Finset.univ ×ˢ {i})
    let ψ := singleLabelCountingPrefix N hN S
    MeasureProb ψ event = (N : ℝ)⁻¹ ∧
      MeasureProb (ApplyGate (TensorGate (QFTMatrix 1)ᴴ (1 : Matrix (Bool × Fin N) (Bool × Fin N) ℂ))
        (PostMeasure ψ event)) (Finset.univ.filter fun p => p.1 = 0) = 1 := by
  dsimp only
  have hmass : MeasureProb (singleLabelCountingPrefix N hN S)
      (Finset.univ ×ˢ (Finset.univ ×ˢ {i})) = (N : ℝ)⁻¹ := by
    rw [source_counting_one_prefix, measureProb_tensorState_right (normalized_ket _),
      measureProb_tensorState_right (normalized_ket _)]
    simp [MeasureProb, bornProb_uniform]
  refine ⟨hmass, ?_⟩
  rw [source_counting_one_fourier, Matrix.conjTranspose_one, tensorGate_one, applyGate_one]
  rw [show (Finset.univ.filter (fun p : Fin 1 × (Bool × Fin N) => p.1 = 0)) = Finset.univ by
    ext p
    simp [Subsingleton.elim p.1 (0 : Fin 1)]]
  exact measureProb_univ (normalized_postMeasure (by rw [hmass]; positivity))

end Qatlib.Papers.QSearchBoyer96.MainResults
