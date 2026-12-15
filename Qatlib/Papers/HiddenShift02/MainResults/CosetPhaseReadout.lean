/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HiddenShift02.MainResults.HiddenCosetAlgorithm
public import Qatlib.Foundations.Information.Instruments.InstrumentCore.Measurement.Basic

@[expose] public section

/-!
# Born probability of the hidden-coset phase readout

[VanDamHallgrenIp2006], Theorem 4, uses a support measurement followed by Fourier
deconvolution. We keep the accepted branch unnormalized so its final Born weight is the
joint probability of accepting and reading the negative shift. The Fourier diagonal uses
the conjugate phase of each nonzero coefficient, with an identity entry at a zero.
The support test and Fourier operations are ideal maps on the finite registers.

[Source](https://arxiv.org/abs/quant-ph/0211140v1)
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Papers.HiddenShift02.MainResults.FourierCore
open Qatlib.Papers.HiddenShift02.MainResults.HiddenCosetAlgorithm

noncomputable section

namespace Qatlib.Papers.HiddenShift02.MainResults.CosetPhaseReadout

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The inverse phase of a coefficient, extended by the identity at zero. -/
def inversePhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else conj z / (‖z‖ : ℂ)

/-- Every entry of the diagonal Fourier correction has unit magnitude. -/
theorem norm_inverse_phase (z : ℂ) : ‖inversePhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [inversePhase, hz]
  · rw [inversePhase, ite_eq_right hz, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

/-- The accepted vector after the support projection and the shifted value phase. Its
scale retains the probability of the first measurement. -/
def cosetPreparation (g : G → ℂ) (s : G) : QState G := by
  classical
  exact fun x => (if g (x + s) = 0 then 1 else g (x + s)) *
    Collapse (Uniform G) (Finset.univ.filter fun y => g (y + s) ≠ 0) x

/-- The accepted state is the shifted function multiplied by the uniform-state amplitude. -/
theorem coset_preparation_eq (g : G → ℂ) (s : G) :
    cosetPreparation g s = fourierScale G • (fun x => g (x + s)) := by
  classical
  funext x
  by_cases hx : g (x + s) = 0 <;>
    simp [cosetPreparation, collapse_apply, Uniform, fourierScale, hx, mul_comm]

/-- Run the Fourier transform, the conjugate-phase diagonal, and the inverse Fourier
transform on the accepted branch. -/
def cosetReadout (g : G → ℂ) (s : G) : QState G :=
  fourierInv fun ψ => inversePhase (fourier g ψ) * fourier (cosetPreparation g s) ψ

/-- The nonzero entries contribute the same real magnitude at the negative shift. -/
theorem coset_readout_at_neg (g : G → ℂ) (s : G) (ρ : ℝ)
    (hflat : ∀ ψ, fourier g ψ ≠ 0 → ‖fourier g ψ‖ = ρ) :
    cosetReadout g s (-s) =
      (Fintype.card G : ℂ)⁻¹ * (ρ : ℂ) *
        ((Finset.univ.filter (fun ψ : AddChar G ℂ => fourier g ψ ≠ 0)).card : ℂ) := by
  classical
  have hphase (z : ℂ) (hz : z ≠ 0) : inversePhase z * z = (‖z‖ : ℂ) := by
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [inversePhase, ite_eq_right hz, div_mul_eq_mul_div]
    apply (div_eq_iff hn).mpr
    rw [mul_comm (conj z), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hterm (ψ : AddChar G ℂ) :
      ψ (-s) * (inversePhase (fourier g ψ) * fourier (cosetPreparation g s) ψ) =
        fourierScale G * (if fourier g ψ ≠ 0 then (ρ : ℂ) else 0) := by
    rw [coset_preparation_eq, fourier_smul, Pi.smul_apply, smul_eq_mul, fourier_shift]
    by_cases h : fourier g ψ = 0
    · simp [h]
    · have hcancel : ψ (-s) * ψ s = 1 := by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      rw [ite_eq_left h]
      calc
        _ = fourierScale G * ((ψ (-s) * ψ s) *
            (inversePhase (fourier g ψ) * fourier g ψ)) := by ring
        _ = _ := by rw [hcancel, one_mul, hphase _ h, hflat ψ h]
  rw [cosetReadout, fourierInv_apply, Finset.sum_congr rfl (fun ψ _ => hterm ψ),
    ← Finset.mul_sum, ← mul_assoc, fourierScale_mul_self, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- The Born weight of preparing the nonzero branch and observing the negative shift is
the product of the time-domain and Fourier-domain support fractions. -/
theorem coset_readout_joint_probability (g : G → ℂ) (s : G) (ρ : ℝ)
    (hg : ∀ x, g x ≠ 0 → ‖g x‖ = 1)
    (hflat : ∀ ψ, fourier g ψ ≠ 0 → ‖fourier g ψ‖ = ρ) :
    BornProb (cosetReadout g s) (-s) = supportFraction g * nonzeroCoefficientFraction g := by
  classical
  let A := (Finset.univ.filter (fun x => g x ≠ 0)).card
  let B := (Finset.univ.filter (fun ψ : AddChar G ℂ => fourier g ψ ≠ 0)).card
  have htime : (∑ x : G, ‖g x‖ ^ 2) = (A : ℝ) := by
    have ht (x : G) : ‖g x‖ ^ 2 = if g x ≠ 0 then (1 : ℝ) else 0 := by
      by_cases h : g x = 0 <;> simp [h, hg]
    rw [Finset.sum_congr rfl (fun x _ => ht x), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfreq : (∑ ψ : AddChar G ℂ, ‖fourier g ψ‖ ^ 2) = (B : ℝ) * ρ ^ 2 := by
    have ht (ψ : AddChar G ℂ) : ‖fourier g ψ‖ ^ 2 =
        if fourier g ψ ≠ 0 then ρ ^ 2 else 0 := by
      by_cases h : fourier g ψ = 0 <;> simp [h, hflat]
    rw [Finset.sum_congr rfl (fun ψ _ => ht ψ), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
  have hmass : (B : ℝ) * ρ ^ 2 = A := hfreq.symm.trans ((sum_normSq_fourier g).trans htime)
  rw [BornProb, coset_readout_at_neg g s ρ hflat]
  simp only [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  unfold supportFraction nonzeroCoefficientFraction
  rw [AddChar.card_eq]
  change ((Fintype.card G : ℝ)⁻¹ ^ 2 * ρ ^ 2 * (B : ℝ) ^ 2) =
    (A : ℝ) / Fintype.card G * ((B : ℝ) / Fintype.card G)
  rw [← hmass]
  ring

end Qatlib.Papers.HiddenShift02.MainResults.CosetPhaseReadout
