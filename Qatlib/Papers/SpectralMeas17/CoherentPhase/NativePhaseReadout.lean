/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpectralMeas17.SignalReadout
public import Qatlib.Concepts.Linear.Spectrum.SpectralReadout.OffGridPhaseReadout
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.KitaevReadout.HadamardTestBitLawSubgoalQuan

@[expose] public section

/-!
# Finite readout of the native spectral walk

For the coefficient-based walk in arXiv:1711.11025v3, the two orthogonal
interior phase modes enter phase estimation through the physical signal state.
The finite Fourier output retains the coherent conditional branch and has
the corresponding two-component Born law. A one-bit Hadamard interrogation
of either phase mode reads the same physical energy.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (inner_self_eq_one)
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.MatrixGeometry
open Qatlib.Foundations.MatrixGeometry.LcuFrame hiding Inner Normalized
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Papers.SpectralMeas17.NativeWalk
open Qatlib.Papers.SpectralMeas17.PauliExpect
open scoped BigOperators

noncomputable section

namespace Qatlib.Papers.SpectralMeas17.CoherentPhase.NativePhaseReadout

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

/-- Phase in turns of the positive (`false`) or negative (`true`) walk mode. -/
def phase (E : ℝ) (neg : Bool) : ℝ :=
  if neg then -(Real.arccos E) / (2 * Real.pi) else Real.arccos E / (2 * Real.pi)

/-- The paired physical walk modes, indexed by the sign of the phase. -/
def mode (α : J → ℝ) (words : J → PauliWord n) (φ : QState (Fin n → Bool))
    (E : ℝ) (neg : Bool) : QState (J × (Fin n → Bool)) :=
  if neg then stateM α words φ E else stateP α words φ E

private theorem phase_angle (E : ℝ) (neg : Bool) :
    2 * Real.pi * phase E neg = if neg then -(Real.arccos E) else Real.arccos E := by
  cases neg <;> simp only [phase, Bool.false_eq_true, ite_false, ite_true] <;>
    field_simp [Real.pi_ne_zero]

/-- Either signed phase factor is an eigenvalue of the actual Pauli-coefficient walk. -/
theorem mode_eigen (α : J → ℝ) (words : J → PauliWord n)
    (φ : QState (Fin n → Bool)) (E : ℝ) (hα : 0 < coefficientScale α)
    (hφ : Normalized φ) (he : normalizedHamiltonian α words *ᵥ φ = (E : ℂ) • φ)
    (hE : E ^ 2 < 1) (neg : Bool) :
    operator α words *ᵥ mode α words φ E neg = eigenPhase (phase E neg) • mode α words φ E neg := by
  have hw := native_eigenvectors α words φ E hα hφ he hE
  rw [eigenPhase_eq_exp_real, phase_angle]
  cases neg
  · exact hw.2.2.2.1
  · simpa only [mode, ite_true, Complex.ofReal_neg] using hw.2.2.2.2.1

private theorem inv_sqrt_sq : invSqrt2 ^ 2 = (1 / 2 : ℂ) := by
  rw [invSqrt2, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem inv_sqrt_norm_sq : ‖invSqrt2‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [← norm_pow, inv_sqrt_sq]
  norm_num

omit [DecidableEq J] in
/-- The input signal is the equal coherent superposition of the two signed modes. -/
theorem signal_decomposition (α : J → ℝ) (words : J → PauliWord n)
    (φ : QState (Fin n → Bool)) (E : ℝ) :
    phi0 (coefficientAmplitude α) φ = ∑ s : Bool, invSqrt2 • mode α words φ E s := by
  funext j
  simp only [Fintype.sum_bool, Finset.sum_apply, mode, Bool.false_eq_true, ite_false, ite_true,
    stateP, stateM, phiP, phiM, Pi.smul_apply, smul_eq_mul]
  let a := phi0 (coefficientAmplitude α) φ j
  let b := Complex.I * phi1 (coefficientAmplitude α) (terms α words) φ E j
  change a = invSqrt2 * (invSqrt2 * (a - b)) + invSqrt2 * (invSqrt2 * (a + b))
  calc
    a = 2 * invSqrt2 ^ 2 * a := by rw [inv_sqrt_sq]; ring
    _ = _ := by ring

/-- The positive and negative physical modes form an orthonormal pair. -/
theorem mode_orthonormal (α : J → ℝ) (words : J → PauliWord n)
    (φ : QState (Fin n → Bool)) (E : ℝ) (hα : 0 < coefficientScale α)
    (hφ : Normalized φ) (he : normalizedHamiltonian α words *ᵥ φ = (E : ℂ) • φ)
    (hE : E ^ 2 < 1) (s t : Bool) :
    Inner (mode α words φ E s) (mode α words φ E t) = if s = t then 1 else 0 := by
  let u := phi0 (coefficientAmplitude α) φ
  let v := phi1 (coefficientAmplitude α) (terms α words) φ E
  have hv := native_plane α words φ E hα hφ he hE
  have hu : LcuFrame.Inner u u = 1 := inner_self_eq_one
    (phi0_normalized _ _ (coefficientAmplitude_normalized α hα) hφ)
  have hvv : LcuFrame.Inner v v = 1 := inner_self_eq_one ((normalized_iff_hilbert _).mpr hv.1)
  have huv : LcuFrame.Inner u v = 0 := (inner_toHilbert u v).symm.trans hv.2
  have hvu : LcuFrame.Inner v u = 0 := by
    rw [← inner_conj_symm' u v, huv, map_zero]
  have hcross : LcuFrame.Inner (stateP α words φ E) (stateM α words φ E) = 0 := by
    change LcuFrame.Inner (invSqrt2 • (u + Complex.I • v)) (invSqrt2 • (u - Complex.I • v)) = 0
    simp only [inner_smul_left', inner_smul_right', inner_add_left', inner_sub_right',
      hu, hvv, huv, hvu, Complex.conj_I, mul_zero, add_zero, mul_one, zero_add]
    have hi : Complex.I * ((starRingEnd ℂ) invSqrt2 * -Complex.I) =
        (starRingEnd ℂ) invSqrt2 * -(Complex.I * Complex.I) := by ring
    rw [hi, Complex.I_mul_I, neg_neg, mul_one, sub_self, mul_zero]
  have hcross' : LcuFrame.Inner (stateM α words φ E) (stateP α words φ E) = 0 := by
    rw [← inner_conj_symm', hcross, map_zero]
  have hw := native_eigenvectors α words φ E hα hφ he hE
  cases s <;> cases t
  · exact inner_self_eq_one ((normalized_iff_hilbert _).mpr hw.2.1)
  · exact hcross
  · exact hcross'
  · exact inner_self_eq_one ((normalized_iff_hilbert _).mpr hw.2.2.1)

/-- For each measured Fourier label the unnormalized data vector is the coherent
two-mode superposition of the corresponding kernel amplitudes. -/
theorem conditioned_vector (M : ℕ) (α : J → ℝ) (words : J → PauliWord n)
    (φ : QState (Fin n → Bool)) (E : ℝ) (hα : 0 < coefficientScale α)
    (hφ : Normalized φ) (he : normalizedHamiltonian α words *ᵥ φ = (E : ℂ) • φ)
    (hE : E ^ 2 < 1) (z : Fin M) :
    (fun j => qpeOutput M (operator α words) (phi0 (coefficientAmplitude α) φ) (z, j)) =
      ∑ s : Bool, (invSqrt2 * qpeKernel M (phase E s) z) • mode α words φ E s := by
  have hmode (s : Bool) : ApplyGate (operator α words) (mode α words φ E s) =
      Complex.exp (2 * Real.pi * Complex.I * phase E s) • mode α words φ E s :=
    mode_eigen α words φ E hα hφ he hE s
  rw [signal_decomposition α words φ E, qpeOutput_sum]
  simp_rw [qpeOutput_eigen _ _ _ _ (hmode _)]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TensorState, mul_assoc]

/-- The Born law of a Fourier label is the equal mixture of the two physical phase kernels. -/
theorem phase_label_probability (M : ℕ) (hM : 0 < M) (α : J → ℝ) (words : J → PauliWord n)
    (φ : QState (Fin n → Bool)) (E : ℝ) (hα : 0 < coefficientScale α)
    (hφ : Normalized φ) (he : normalizedHamiltonian α words *ᵥ φ = (E : ℂ) • φ)
    (hE : E ^ 2 < 1) (z : Fin M) :
    MarginalProbLeft (qpeOutput M (operator α words) (phi0 (coefficientAmplitude α) φ)) {z} =
      (‖qpeKernel M (phase E false) z‖ ^ 2 + ‖qpeKernel M (phase E true) z‖ ^ 2) / 2 := by
  rw [signal_decomposition α words φ E]
  have h := (offgrid_qpe_eigen_and_spectral_law M (operator α words)
    (phi0 (coefficientAmplitude α) φ) 0 hM).2 Bool (mode α words φ E)
    (fun _ => invSqrt2) (phase E)
    (by
      intro s t
      by_cases hst : s = t <;> simpa [hst] using! mode_orthonormal α words φ E hα hφ he hE s t)
    (mode_eigen α words φ E hα hφ he hE) z
  rw [h, Fintype.sum_bool, inv_sqrt_norm_sq]
  ring

/-- The actual controlled-walk Hadamard test gives the native energy-dependent bit law
for either sign, leaving the eigenmode in the data register. -/
theorem hadamard_readout (α : J → ℝ) (words : J → PauliWord n)
    (φ : QState (Fin n → Bool)) (E : ℝ) (hα : 0 < coefficientScale α)
    (hφ : Normalized φ) (he : normalizedHamiltonian α words *ᵥ φ = (E : ℂ) • φ)
    (hE : E ^ 2 < 1) (s : Bool) :
    ApplyGate (hadamardTestGate (J × (Fin n → Bool)) (operator α words))
      (TensorState (mode α words φ E s) (Ket false)) =
        TensorState (mode α words φ E s) (hadamardTestBitState (eigenPhase (phase E s))) ∧
      BornProb (hadamardTestBitState (eigenPhase (phase E s))) false = (1 + E) / 2 ∧
      BornProb (hadamardTestBitState (eigenPhase (phase E s))) true = (1 - E) / 2 := by
  have h := hadamardTestBitLawSubgoal _ (operator α words) (mode α words φ E s) (phase E s)
    (mode_eigen α words φ E hα hφ he hE s)
  have hcos := (native_eigenvectors α words φ E hα hφ he hE).2.2.2.2.2
  rw [phase_angle] at h
  cases s <;> simpa [hcos, Real.cos_neg] using h

end Qatlib.Papers.SpectralMeas17.CoherentPhase.NativePhaseReadout
