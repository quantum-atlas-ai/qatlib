/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.Search.Walks.WalkSearch.RankOneSpectralSearch
public import Qatlib.Papers.EnergySpec09.MainResults.SuccessProbability
public import Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation.PoweredProgram

@[expose] public section

/-!
# Molecular phase estimation with finite precision

[WangEtAl2008], Section II, equations (6)–(10), uses binary controlled powers and a Fourier
readout on a trial state expanded in energy eigenstates. For arbitrary real eigenphases, we
identify the output law of this circuit and bound the probability of reading within one grid
spacing of a target phase by its initial squared overlap times `8 / π²`.

The resource count treats each controlled power as one device call and counts exact local
Fourier gates separately. The trial state and evolution operator are inputs. The count excludes
their synthesis and classical preprocessing. Phase accuracy is circular, so energies decoded
from the phases are subject to aliasing.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.EnergySpec09.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (hamiltonianEvolution_eigenvector)
open Qatlib.Papers.EnergySpec09.MainResults (tensorState_sum inner_eq_coeff)
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation.PoweredProgram

open scoped Classical

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- Execution distributes over a finite spectral expansion by linearity of each instruction. -/
private theorem execute_sum (U : Matrix I I ℂ) {m : ℕ} (ss : List (Instruction m))
    (c : J → ℂ) (w : J → QState (Reg m × I)) :
    execute U ss (∑ j, c j • w j) = ∑ j, c j • execute U ss (w j) := by
  induction ss generalizing w with
  | nil => rfl
  | cons s ss ih =>
      simp only [execute, ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
      exact ih _

/-- Execute the binary controlled powers and inverse Fourier transform, starting with the phase
register at zero and the supplied trial state in the system register. -/
def molecularPhaseReadout (m : ℕ) (U : Matrix I I ℂ) (ψ : QState I) :
    QState (Reg m × I) :=
  execute U (word m) (TensorState (Ket (ZeroStr m)) ψ)

/-- On a trial state expanded in eigenstates, the executed binary circuit agrees coordinatewise
with the finite Fourier phase-estimation output after interpreting the bits as an integer. -/
theorem molecular_phase_readout_apply (m : ℕ) (U : Matrix I I ℂ)
    (c : J → ℂ) (v : J → QState I) (phase : J → ℝ)
    (heig : ∀ j, U *ᵥ v j = Complex.exp (2 * Real.pi * Complex.I * phase j) • v j)
    (z : Reg m) (i : I) :
    molecularPhaseReadout m U (∑ j, c j • v j) (z, i) =
      OffGridPhaseReadout.qpeOutput (2 ^ m) U (∑ j, c j • v j) (bitVecEquiv m z, i) := by
  rw [molecularPhaseReadout, tensorState_sum, execute_sum, qpeOutput_sum]
  simp_rw [word_run m U _ _ (heig _), qpeOutput_eigen _ U _ _ (heig _)]
  simp only [Finset.sum_apply, Pi.smul_apply, TensorState, relabelState,
    Function.comp_apply, Equiv.symm_symm]

/-- Phase-register labels within one grid spacing of a target phase, with distance measured
modulo one turn. -/
def molecularPhaseWindow (m : ℕ) (phase : ℝ) : Finset (Reg m) :=
  (Finset.univ.filter (fun z : Fin (2 ^ m) =>
    phaseDistance phase ((z.val : ℝ) / (2 ^ m : ℕ)) ≤ 1 / (2 ^ m : ℕ))).map
      (bitVecEquiv m).symm.toEmbedding

/-- For an orthonormal eigenstate expansion, the actual circuit's probability of reading within
one grid spacing of a target eigenphase is at least `8 / π²` times the squared overlap. The
same circuit uses exactly `m` controlled-power calls and the stated number of local gates. The
phases may coincide or lie between grid points. -/
theorem molecular_phase_readout_window_and_cost (m : ℕ) (hm : 0 < m) (U : Matrix I I ℂ)
    (c : J → ℂ) (v : J → QState I) (phase : J → ℝ)
    (horth : ∀ j k, Inner (v j) (v k) = if j = k then 1 else 0)
    (heig : ∀ j, U *ᵥ v j = Complex.exp (2 * Real.pi * Complex.I * phase j) • v j)
    (target : J) :
    8 / Real.pi ^ 2 * ‖Inner (v target) (∑ j, c j • v j)‖ ^ 2 ≤
      MeasureProb (molecularPhaseReadout m U (∑ j, c j • v j))
        (molecularPhaseWindow m (phase target) ×ˢ (Finset.univ : Finset I)) ∧
    deviceCalls (word m) = m ∧
    localGates (word m) = m + (m + m * (m - 1) / 2 + m / 2) := by
  refine ⟨?_, word_resources m⟩
  let M := 2 ^ m
  let W := Finset.univ.filter (fun z : Fin M =>
    phaseDistance (phase target) ((z.val : ℝ) / (M : ℝ)) ≤ 1 / (M : ℝ))
  have hM : 2 ≤ M := by
    simpa [M] using (Nat.pow_le_pow_right (by decide : 0 < 2) hm : 2 ^ 1 ≤ 2 ^ m)
  have hread : ∀ z : Fin M,
      MarginalProbLeft (OffGridPhaseReadout.qpeOutput M U (∑ j, c j • v j)) {z} =
        ∑ j, ‖c j‖ ^ 2 * ‖qpeKernel M (phase j) z‖ ^ 2 :=
    (offgrid_qpe_eigen_and_spectral_law M U (v target) (phase target) (by omega)).2
      J v c phase horth heig
  have hmass :
      MeasureProb (molecularPhaseReadout m U (∑ j, c j • v j))
        (molecularPhaseWindow m (phase target) ×ˢ (Finset.univ : Finset I)) =
      ∑ z ∈ W, ∑ j, ‖c j‖ ^ 2 * ‖qpeKernel M (phase j) z‖ ^ 2 := by
    simp only [molecularPhaseWindow, MeasureProb, Finset.sum_product, Finset.sum_map]
    change (∑ z ∈ W, ∑ i, BornProb (molecularPhaseReadout m U (∑ j, c j • v j))
      ((bitVecEquiv m).symm z, i)) = _
    apply Finset.sum_congr rfl
    intro z _
    rw [← hread z]
    simp only [MarginalProbLeft, MeasureProb, Finset.sum_product, Finset.sum_singleton, BornProb]
    apply Finset.sum_congr rfl
    intro i _
    rw [molecular_phase_readout_apply m U c v phase heig, Equiv.apply_symm_apply]
  rw [hmass, inner_eq_coeff c v horth target]
  calc
    8 / Real.pi ^ 2 * ‖c target‖ ^ 2 ≤
        (∑ z ∈ W, ‖qpeKernel M (phase target) z‖ ^ 2) * ‖c target‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (offgrid_phase_window_probability M (phase target) hM)
        (sq_nonneg _)
    _ = ∑ z ∈ W, ‖c target‖ ^ 2 * ‖qpeKernel M (phase target) z‖ ^ 2 := by
      rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ z ∈ W, ∑ j, ‖c j‖ ^ 2 * ‖qpeKernel M (phase j) z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro z _
      exact Finset.single_le_sum (f := fun j : J => ‖c j‖ ^ 2 * ‖qpeKernel M (phase j) z‖ ^ 2)
        (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ target)

/-- With exact time evolution generated by a finite Hermitian Hamiltonian, the prepared trial
state gives a normalized output and the overlap-weighted phase-window guarantee. The phase of
energy `E` is `-t * E / (2π)` modulo one turn, as follows from the evolution in
[WangEtAl2008], Section II. The resource count charges the controlled powers of the exact
evolution and the local phase-register gates. -/
theorem molecular_hamiltonian_readout_window_and_cost (m : ℕ) (hm : 0 < m)
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (t : ℝ)
    (c : J → ℂ) (v : J → QState I) (energy : J → ℝ)
    (horth : ∀ j k, Inner (v j) (v k) = if j = k then 1 else 0)
    (heig : ∀ j, H *ᵥ v j = (energy j : ℂ) • v j)
    (htrial : Normalized (∑ j, c j • v j)) (target : J) :
    Normalized (molecularPhaseReadout m (HamiltonianEvolution H t) (∑ j, c j • v j)) ∧
    8 / Real.pi ^ 2 * ‖Inner (v target) (∑ j, c j • v j)‖ ^ 2 ≤
      MeasureProb (molecularPhaseReadout m (HamiltonianEvolution H t) (∑ j, c j • v j))
        (molecularPhaseWindow m (-t * energy target / (2 * Real.pi)) ×ˢ
          (Finset.univ : Finset I)) ∧
    deviceCalls (word m) = m ∧
    localGates (word m) = m + (m + m * (m - 1) / 2 + m / 2) := by
  refine ⟨execute_normalized (hamiltonianEvolution_unitary hH t) (word m)
    (normalized_tensorState (normalized_ket (ZeroStr m)) htrial), ?_⟩
  apply molecular_phase_readout_window_and_cost m hm _ c v
    (fun j => -t * energy j / (2 * Real.pi)) horth _ target
  intro j
  rw [hamiltonianEvolution_eigenvector H (v j) (energy j) t (heig j)]
  congr 2
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ]

end Qatlib.Papers.EnergySpec09.MainResults
