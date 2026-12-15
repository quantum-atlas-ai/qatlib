/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.Fourier.FourierRecovery.ModularFourier.FiniteHarmonic.State
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Finite Fourier readout of extrapolated dihedral coset states

For [ChenHuLiuLuoTu2025], Theorem 46, the first Fourier transform gives a uniform
classical label and imprints a linear phase on the remaining register. The
second Fourier transform translates the transformed envelope by the negative
secret inner product. The identities hold for an arbitrary finite envelope.
The Gaussian extension from residue representatives to integers and the Poisson
summation estimate are separate analytic steps.

[arXiv:2310.00644v2](https://arxiv.org/abs/2310.00644v2)
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QuantumLWE25.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic (fourierScale norm_fourierScale_sq)
open scoped BigOperators

/-- The positive-sign Fourier transform on a modular register with unitary scaling. -/
def positiveModularFourier {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (b : ZMod q) : ℂ :=
  fourierScale (ZMod q) * ∑ j, ZMod.stdAddChar (j * b) * f j

/-- The Fourier transform of the second EDCP register, with output indexed by
the character `w ↦ ω^{⟨a,w⟩}` using the positive sign. -/
def edcpFourierRegister {q n : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (v s a : Fin n → ZMod q) (j : ZMod q) : ℂ :=
  fourierScale (Fin n → ZMod q) * ∑ w : Fin n → ZMod q,
    ZMod.stdAddChar (∑ i, a i * w i) * (if w = (fun i => v i + j * s i) then f j else 0)

/-- Fourier readout of the second EDCP register is uniform for a normalized
envelope. Its first-register amplitudes factor into the Fourier scale, a global
offset phase, and the envelope with the secret-dependent linear phase. -/
theorem edcp_fourier_uniform_readout {q n : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (v s a : Fin n → ZMod q) (hf : Normalized f) :
    (∀ j, edcpFourierRegister f v s a j =
      (fourierScale (Fin n → ZMod q) * ZMod.stdAddChar (∑ i, a i * v i)) *
        (ZMod.stdAddChar (j * ∑ i, a i * s i) * f j)) ∧
    (∑ j, BornProb (edcpFourierRegister f v s a) j) =
      (Fintype.card (Fin n → ZMod q) : ℝ)⁻¹ := by
  have hsum (j : ZMod q) :
      (∑ i, a i * (v i + j * s i)) = (∑ i, a i * v i) + j * ∑ i, a i * s i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hphase (j : ZMod q) : edcpFourierRegister f v s a j =
      (fourierScale (Fin n → ZMod q) * ZMod.stdAddChar (∑ i, a i * v i)) *
        (ZMod.stdAddChar (j * ∑ i, a i * s i) * f j) := by
    simp only [edcpFourierRegister, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hsum, AddChar.map_add_eq_mul]
    ring
  refine ⟨hphase, ?_⟩
  simp only [BornProb, hphase, norm_mul, AddChar.norm_apply, mul_one, one_mul,
    mul_pow, norm_fourierScale_sq, ← Finset.mul_sum]
  change (∑ j, ‖f j‖ ^ 2) = 1 at hf
  rw [hf, mul_one]

/-- The second Fourier transform sends the phase-modulated envelope in a
readout branch to the envelope's Fourier transform shifted by `-⟨a,s⟩`,
with the same global offset phase and branch scale. -/
theorem edcp_fourier_translates_envelope {q n : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (v s a : Fin n → ZMod q) (hf : Normalized f) (b : ZMod q) :
    positiveModularFourier (edcpFourierRegister f v s a) b =
      (fourierScale (Fin n → ZMod q) * ZMod.stdAddChar (∑ i, a i * v i)) *
        positiveModularFourier f (b + ∑ i, a i * s i) := by
  have hsum : (∑ j, ZMod.stdAddChar (j * b) * edcpFourierRegister f v s a j) =
      (fourierScale (Fin n → ZMod q) * ZMod.stdAddChar (∑ i, a i * v i)) *
        ∑ j, ZMod.stdAddChar (j * (b + ∑ i, a i * s i)) * f j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(edcp_fourier_uniform_readout f v s a hf).1 j, mul_add, AddChar.map_add_eq_mul]
    ring
  simp only [positiveModularFourier, hsum]
  ring

end Qatlib.Papers.QuantumLWE25.MainResults
