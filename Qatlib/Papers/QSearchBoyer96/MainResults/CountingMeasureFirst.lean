/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.CountingSampler
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.LocalAmplitudeEstimation
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.CyclicPeriodSampling

@[expose] public section

/-!
# Measuring the data register before Fourier counting

In [BoyerEtAl1998], Section 5 of [the 1996 preprint](https://arxiv.org/abs/quant-ph/9605034v1),
controlled Grover powers are followed by a measurement of the data register.
The count register is then Fourier transformed and measured. We identify the
actual counted circuit before its last gate and prove the conditional state
and joint readout law in that order.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QSearchBoyer96.MainResults

open Matrix
open scoped Classical
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Papers.QSearchBoyer96.MainResults

/-- The counted word's state immediately before the last Fourier gate. -/
noncomputable def sourceCountingPrefix (N P : ℕ) (hN : 0 < N) (hP : 2 ≤ P)
    (S : Finset (Fin N)) : QState (Fin P × (Bool × Fin N)) :=
  let A := QFTMatrix N
  let j : Fin N := ⟨0, hN⟩
  Run (aeControlledGate P (preparedMark S)) (localAEFlagWord P A j)
    (ApplyGate (TensorGate (QFTMatrix P) (1 : Matrix (Bool × Fin N) (Bool × Fin N) ℂ))
      (ApplyGate (TensorGate (1 : Matrix (Fin P) (Fin P) ℂ)
        (TensorGate (1 : Matrix Bool Bool ℂ) A))
          (TensorState (Ket (⟨0, by omega⟩ : Fin P)) (TensorState (Ket false) (Ket j)))))

/-- The last gate of the counted word acts on the phase register only. -/
theorem source_counting_output_of_prefix (N P : ℕ) (hN : 0 < N) (hP : 2 ≤ P)
    (S : Finset (Fin N)) :
    sourceCountingOutput N P hN hP S =
      ApplyGate (TensorGate (QFTMatrix P)ᴴ (1 : Matrix (Bool × Fin N) (Bool × Fin N) ℂ))
        (sourceCountingPrefix N P hN hP S) :=
  countedAECircuit_run_any P _ _ S _

/-- The prefix is the source's controlled powers acting on the uniform time
and data registers, with its scratch flag cleared. -/
theorem source_counting_prefix_state (N P : ℕ) (hN : 0 < N) (hP : 2 ≤ P)
    (S : Finset (Fin N)) :
    sourceCountingPrefix N P hN hP S =
      phaseFlagEmbed P (ApplyGate (ControlledPowers (Diffusion (Fin N) * SetOracle S) P)
        (TensorState (Uniform (Fin P)) (Uniform (Fin N)))) := by
  let A := QFTMatrix N
  let j : Fin N := ⟨0, hN⟩
  let V := TensorGate (QFTMatrix P)ᴴ (1 : Matrix (Bool × Fin N) (Bool × Fin N) ℂ)
  let W := TensorGate (QFTMatrix P) (1 : Matrix (Bool × Fin N) (Bool × Fin N) ℂ)
  have hWV : W * V = 1 := by
    have hF := Matrix.mem_unitaryGroup_iff.mp (qftMatrix_unitary (show 0 < P by omega))
    rw [Matrix.star_eq_conjTranspose] at hF
    dsimp [W, V]
    rw [tensorGate_mul, hF, mul_one, tensorGate_one]
  have hcancel (ψ : QState (Fin P × (Bool × Fin N))) : ApplyGate W (ApplyGate V ψ) = ψ := by
    rw [← applyGate_mul, hWV, applyGate_one]
  have hprep : preparedAAState A j = Uniform (Fin N) :=
    applyGate_qftMatrix_ket_zero N hN
  have hout : sourceCountingOutput N P hN hP S =
      phaseFlagEmbed P (qpeOutput P (preparedAAIterate A j S) (preparedAAState A j)) :=
    countedAE_output P (by omega) A j S
  rw [actual_counting_iterate_is_grover N hN S, hprep] at hout
  have huse :
      ApplyGate V (sourceCountingPrefix N P hN hP S) =
        ApplyGate V (phaseFlagEmbed P
          (ApplyGate (ControlledPowers (Diffusion (Fin N) * SetOracle S) P)
            (TensorState (Uniform (Fin P)) (Uniform (Fin N))))) := by
    rw [← source_counting_output_of_prefix N P hN hP S, hout]
    unfold qpeOutput
    rw [show (fun _ : Fin P => (Real.sqrt (P : ℝ) : ℂ)⁻¹) = Uniform (Fin P) by
      funext z
      simp [Uniform]]
    exact (phaseFlagEmbed_phaseGate P _ _).symm
  simpa only [hcancel] using congrArg (ApplyGate W) huse

/-- At counter label `j`, the data amplitude is the `j`th Grover iterate
scaled by the uniform counter amplitude. -/
theorem source_counting_prefix_amplitude (N P : ℕ) (hN : 0 < N) (hP : 2 ≤ P)
    (S : Finset (Fin N)) (j : Fin P) (i : Fin N) :
    sourceCountingPrefix N P hN hP S (j, false, i) =
      Uniform (Fin P) j * ApplyGate ((Diffusion (Fin N) * SetOracle S) ^ j.val)
        (Uniform (Fin N)) i := by
  rw [source_counting_prefix_state]
  let G := Diffusion (Fin N) * SetOracle S
  change ApplyGate (ControlledPowers G P)
    (TensorState (Uniform (Fin P)) (Uniform (Fin N))) (j, i) = _
  simp only [ApplyGate, Matrix.mulVec, dotProduct, ControlledPowers, Matrix.of_apply,
    TensorState, Fintype.sum_prod_type]
  have hs (x : Fin P) :
      (∑ k : Fin N, (if j = x then (G ^ x.val) i k else 0) *
          (Uniform (Fin P) x * Uniform (Fin N) k)) =
        if j = x then ∑ k : Fin N, (G ^ x.val) i k *
          (Uniform (Fin P) x * Uniform (Fin N) k) else 0 := by
    by_cases h : j = x <;> simp [h]
  rw [Finset.sum_congr rfl (fun x _ => hs x)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The computational-basis event that the data register reads `i`. -/
def sourceCountingDataEvent (P : ℕ) {N : ℕ} (i : Fin N) :
    Finset (Fin P × (Bool × Fin N)) :=
  Finset.univ.filter (fun p => p.2.2 = i)

/-- The source's normalized time-register amplitudes, conditional on observing
data label `i` with positive probability before the last Fourier gate. -/
theorem source_counting_conditioned_counter (N P : ℕ) (hN : 0 < N) (hP : 2 ≤ P)
    (S : Finset (Fin N)) (i : Fin N)
    (hi : 0 < MeasureProb (sourceCountingPrefix N P hN hP S) (sourceCountingDataEvent P i)) :
    Normalized (PostMeasure (sourceCountingPrefix N P hN hP S) (sourceCountingDataEvent P i)) ∧
    ∀ j : Fin P, PostMeasure (sourceCountingPrefix N P hN hP S)
        (sourceCountingDataEvent P i) (j, false, i) =
      (Real.sqrt (MeasureProb (sourceCountingPrefix N P hN hP S)
        (sourceCountingDataEvent P i)) : ℂ)⁻¹ *
        (Uniform (Fin P) j * ApplyGate ((Diffusion (Fin N) * SetOracle S) ^ j.val)
          (Uniform (Fin N)) i) := by
  refine ⟨normalized_postMeasure hi, fun j => ?_⟩
  simp only [PostMeasure, collapse_apply, sourceCountingDataEvent, Finset.mem_filter,
    Finset.mem_univ, true_and, ite_true]
  rw [source_counting_prefix_amplitude]

/-- The last Fourier gate commutes with retaining any one recorded data
outcome. Each unnormalized branch therefore has the same time-register Born
weight as measuring that data basis outcome at the end. -/
theorem source_counting_data_first_branch (N P : ℕ) (hN : 0 < N) (hP : 2 ≤ P)
    (S : Finset (Fin N)) (i : Fin N) :
    ApplyGate (TensorGate (QFTMatrix P)ᴴ (1 : Matrix (Bool × Fin N) (Bool × Fin N) ℂ))
      (Collapse (sourceCountingPrefix N P hN hP S) (sourceCountingDataEvent P i)) =
        Collapse (sourceCountingOutput N P hN hP S) (sourceCountingDataEvent P i) := by
  funext p
  obtain ⟨z, b, k⟩ := p
  rw [source_counting_output_of_prefix, applyGate_tensorGate_one_left_slice, collapse_apply]
  by_cases hk : k = i
  · have hmem : (z, b, k) ∈ sourceCountingDataEvent P i := by
      simp [sourceCountingDataEvent, hk]
    have hs : (fun x : Fin P => Collapse (sourceCountingPrefix N P hN hP S)
        (sourceCountingDataEvent P i) (x, b, k)) = fun x => sourceCountingPrefix N P hN hP S (x, b, k) := by
      funext x
      simp [collapse_apply, sourceCountingDataEvent, hk]
    rw [hs, ite_eq_left hmem, applyGate_tensorGate_one_left_slice]
  · have hnmem : (z, b, k) ∉ sourceCountingDataEvent P i := by
      simp [sourceCountingDataEvent, hk]
    have hs : (fun x : Fin P => Collapse (sourceCountingPrefix N P hN hP S)
        (sourceCountingDataEvent P i) (x, b, k)) = fun _ => 0 := by
      funext x
      simp [collapse_apply, sourceCountingDataEvent, hk]
    rw [hs, ite_eq_right hnmem]
    simp [ApplyGate, Matrix.mulVec, dotProduct]

/-- Summing the probabilities of early data branches reproduces the actual
count-register measurement, including zero-mass data outcomes. -/
theorem source_counting_data_first_law (N P : ℕ) (hN : 0 < N) (hP : 2 ≤ P)
    (S : Finset (Fin N)) (z : Fin P) :
    ∑ i : Fin N, MeasureProb
      (ApplyGate (TensorGate (QFTMatrix P)ᴴ (1 : Matrix (Bool × Fin N) (Bool × Fin N) ℂ))
        (Collapse (sourceCountingPrefix N P hN hP S) (sourceCountingDataEvent P i)))
      {p | p.1 = z} =
        MeasureProb (sourceCountingOutput N P hN hP S) {p | p.1 = z} := by
  simp_rw [source_counting_data_first_branch]
  simp_rw [MeasureProb, bornProb_collapse]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [sourceCountingDataEvent]

end Qatlib.Papers.QSearchBoyer96.MainResults
