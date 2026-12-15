/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OptionPricing21.MainResults.SourceMainResults
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.PhaseEstimation
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Fourier-basis dilation and readout for Black–Scholes dynamics

The additional ancilla of Eq. (6) acts separately at each momentum. The squared norm
in Eqs. (19)–(21) is the sum of squared payoff coefficients with multiplicity two.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Qatlib.Papers.OptionPricing21

open Qatlib.Papers.OptionPricing21.MainResults
open Qatlib.Concepts.SpectralFilter.PhaseReadout (QFTMatrix qftMatrix_apply qftMatrix_unitary
  primRoot_zpow_eq_exp)

/-- The positive contraction eigenvalue of the discretized dissipative propagator. -/
noncomputable def decay (Nx : ℕ) (δx T r σ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-T * (σ ^ 2 * momentum Nx δx k ^ 2 / 2 + r))

/-- Nonnegative time and rate put every momentum eigenvalue in `[0, 1]`. -/
theorem decay_mem_Icc (Nx : ℕ) (δx T r σ : ℝ) (hT : 0 ≤ T) (hr : 0 ≤ r) (k : ℕ) :
    decay Nx δx T r σ k ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 0 ≤ σ ^ 2 * momentum Nx δx k ^ 2 / 2 + r := by positivity
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hT h])⟩

/-- The exact two-flag momentum block of Eq. (6). -/
noncomputable def dilationBlock (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (Real.sqrt (1 - a ^ 2) : ℂ);
     (Real.sqrt (1 - a ^ 2) : ℂ), -(a : ℂ)]

/-- The two-flag block is unitary for a scalar contraction. -/
theorem dilationBlock_unitary (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    dilationBlock a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 by nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)])
  have hc : (Real.sqrt (1 - a ^ 2) : ℂ) ^ 2 = 1 - (a : ℂ) ^ 2 := by
    exact_mod_cast hs
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilationBlock, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> rw [hc] <;> ring

/-- The full momentum-space unitary on the register and one extra flag. -/
noncomputable def dilation (Nx : ℕ) (δx T r σ : ℝ) :
    Matrix (Fin 2 × Fin Nx) (Fin 2 × Fin Nx) ℂ :=
  Matrix.blockDiagonal fun k => dilationBlock (decay Nx δx T r σ k)

/-- The whole dilation is unitary when each momentum eigenvalue is a contraction. -/
theorem dilation_unitary (Nx : ℕ) (δx T r σ : ℝ) (hT : 0 ≤ T) (hr : 0 ≤ r) :
    dilation Nx δx T r σ ∈ Matrix.unitaryGroup (Fin 2 × Fin Nx) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold dilation
  rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_one]
  congr 1
  funext k
  simpa only [Matrix.star_eq_conjTranspose, Pi.one_apply] using
    Matrix.mem_unitaryGroup_iff.mp
      (dilationBlock_unitary _ (decay_mem_Icc Nx δx T r σ hT hr k))

/-- A grid with `n` qubits uses exactly one more qubit for the embedding. -/
theorem dilation_register_card (n : ℕ) :
    Fintype.card (Fin 2 × Fin (gridSize n)) = 2 ^ (n + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, gridSize, pow_succ, Nat.mul_comm]

/-- The reflected position profile prior to division by `√Λ`. -/
noncomputable def payoffProfile (Nx Nmax : ℕ) (xmax δx K : ℝ) (j : ℕ) : ℝ :=
  if j ≤ Nmax then K - Real.exp (-xmax / 2 + (j : ℝ) * δx)
  else if j ∈ Finset.Icc (Nx - 1 - Nmax) (Nx - 1) then
    K - Real.exp (-xmax / 2 + (((Nx : ℝ) - 1) - (j : ℝ)) * δx)
  else 0

private theorem sum_payoffProfile (Nx Nmax : ℕ) (xmax δx K : ℝ)
    (hsep : Nmax < Nx - 1 - Nmax) {R : Type*} [AddCommMonoid R]
    (f : ℕ → ℝ → R) (hf : ∀ j, f j 0 = 0) :
    (∑ j ∈ Finset.range Nx, f j (payoffProfile Nx Nmax xmax δx K j)) =
      (∑ j ∈ Finset.range (Nmax + 1), f j (K - Real.exp (-xmax / 2 + (j : ℝ) * δx))) +
      ∑ j ∈ Finset.Icc (Nx - 1 - Nmax) (Nx - 1),
        f j (K - Real.exp (-xmax / 2 + (((Nx : ℝ) - 1) - (j : ℝ)) * δx)) := by
  have hleft : (Finset.range Nx).filter (· ≤ Nmax) = Finset.range (Nmax + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hright : (Finset.range Nx).filter (· ∈ Finset.Icc (Nx - 1 - Nmax) (Nx - 1)) =
      Finset.Icc (Nx - 1 - Nmax) (Nx - 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← hleft, ← hright, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hl : j ≤ Nmax
  · have hnr : j ∉ Finset.Icc (Nx - 1 - Nmax) (Nx - 1) := by
      rw [Finset.mem_Icc]
      omega
    simp [payoffProfile, hl, hnr]
  · by_cases hh : j ∈ Finset.Icc (Nx - 1 - Nmax) (Nx - 1)
    · simp [payoffProfile, hl, hh]
    · simp [payoffProfile, hl, hh, hf]

/-- Disjoint reflected support gives the squared norm printed in Eq. (19). -/
theorem payoffProfile_normSq (Nx Nmax : ℕ) (xmax δx K : ℝ)
    (hsep : Nmax < Nx - 1 - Nmax) :
    (∑ j ∈ Finset.range Nx, payoffProfile Nx Nmax xmax δx K j ^ 2) =
      LambdaNorm Nmax xmax δx K := by
  rw [sum_payoffProfile Nx Nmax xmax δx K hsep (fun _ c => c ^ 2) (by simp), LambdaNorm]
  have hreflect : (∑ j ∈ Finset.Icc (Nx - 1 - Nmax) (Nx - 1),
        (K - Real.exp (-xmax / 2 + (((Nx : ℝ) - 1) - (j : ℝ)) * δx)) ^ 2) =
      ∑ j ∈ Finset.range (Nmax + 1), (K - Real.exp (-xmax / 2 + (j : ℝ) * δx)) ^ 2 := by
    refine Finset.sum_bij (fun j _ => Nx - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro i hi j hj heq
      rw [Finset.mem_Icc] at hi hj
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨Nx - 1 - i, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      have hj' := (Finset.mem_Icc.mp hj).2
      have hc : (((Nx : ℝ) - 1) - (j : ℝ)) = ((Nx - 1 - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hj', Nat.cast_sub (show 1 ≤ Nx by omega), Nat.cast_one]
      rw [hc]
  rw [hreflect, two_mul]

/-- Eq. (20) in the Fourier basis, with the squared norm from Eq. (19). -/
noncomputable def fourierPayoff (Nx Nmax : ℕ) (xmax δx K : ℝ) (k : Fin Nx) : ℂ :=
  (ampFirst Nmax Nx xmax δx K k + ampSecond Nmax Nx xmax δx K k) /
    (Real.sqrt ((Nx : ℝ) * LambdaNorm Nmax xmax δx K) : ℂ)

/-- The prepared position vector, normalized by the reflected squared norm. -/
noncomputable def positionPayoff (Nx Nmax : ℕ) (xmax δx K : ℝ) (j : Fin Nx) : ℂ :=
  (payoffProfile Nx Nmax xmax δx K j : ℂ) / (Real.sqrt (LambdaNorm Nmax xmax δx K) : ℂ)

/-- The reflected position vector has unit norm for disjoint supports and positive `Λ`. -/
theorem positionPayoff_normalized (Nx Nmax : ℕ) (xmax δx K : ℝ)
    (hsep : Nmax < Nx - 1 - Nmax) (hΛ : 0 < LambdaNorm Nmax xmax δx K) :
    (∑ j : Fin Nx, Complex.normSq (positionPayoff Nx Nmax xmax δx K j)) = 1 := by
  simp only [positionPayoff, Complex.normSq_div, Complex.normSq_ofReal, ← pow_two,
    Real.sq_sqrt hΛ.le]
  rw [← Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun i => payoffProfile Nx Nmax xmax δx K i ^ 2) Nx,
    payoffProfile_normSq Nx Nmax xmax δx K hsep, div_self hΛ.ne']

/-- Applying the unitary discrete Fourier transform gives the two sums in Eq. (21). -/
theorem qft_positionPayoff (Nx Nmax : ℕ) (xmax δx K : ℝ)
    (hsep : Nmax < Nx - 1 - Nmax) :
    QFTMatrix Nx *ᵥ positionPayoff Nx Nmax xmax δx K = fourierPayoff Nx Nmax xmax δx K := by
  funext k
  let phase := fun j : ℕ => Complex.exp (Complex.I * (2 * Real.pi * (k.val : ℝ) *
    (j : ℝ) / (Nx : ℝ)))
  let den : ℂ := Real.sqrt ((Nx : ℝ) * LambdaNorm Nmax xmax δx K)
  have hsqrt : den = (Real.sqrt (Nx : ℝ) : ℂ) * (Real.sqrt (LambdaNorm Nmax xmax δx K) : ℂ) := by
    dsimp [den]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  have hterm (j : Fin Nx) :
      QFTMatrix Nx k j * positionPayoff Nx Nmax xmax δx K j =
        (payoffProfile Nx Nmax xmax δx K j : ℂ) * phase j / den := by
    rw [qftMatrix_apply, primRoot_zpow_eq_exp, positionPayoff, hsqrt]
    have hp : Complex.exp (2 * Real.pi * Complex.I *
        ((((k.val : ℤ) * (j.val : ℤ) : ℤ) : ℝ) / (Nx : ℝ))) = phase j := by
      dsimp [phase]
      congr 1
      push_cast
      ring
    rw [hp, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  simp only [Matrix.mulVec, dotProduct, hterm]
  rw [← Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun j => (payoffProfile Nx Nmax xmax δx K j : ℂ) * phase j) Nx,
    sum_payoffProfile Nx Nmax xmax δx K hsep (fun j c => (c : ℂ) * phase j) (by simp)]
  rfl

/-- Fourier transformation preserves the normalization of the reflected payoff vector. -/
theorem fourierPayoff_normalized (Nx Nmax : ℕ) (xmax δx K : ℝ)
    (hsep : Nmax < Nx - 1 - Nmax) (hΛ : 0 < LambdaNorm Nmax xmax δx K) :
    (∑ k : Fin Nx, Complex.normSq (fourierPayoff Nx Nmax xmax δx K k)) = 1 := by
  rw [← qft_positionPayoff Nx Nmax xmax δx K hsep]
  exact (Qatlib.Foundations.PureStateMath.sum_normSq_mulVec_of_mem_unitaryGroup
    (qftMatrix_unitary (show 0 < Nx by omega)) _).trans
    (positionPayoff_normalized Nx Nmax xmax δx K hsep hΛ)

/-- Initialize the added flag in its zero basis state. -/
def flagZero {Nx : ℕ} (v : Fin Nx → ℂ) (i : Fin 2 × Fin Nx) : ℂ :=
  if i.1 = 0 then v i.2 else 0

/-- Reading the flag as zero applies the dissipative multiplier at each momentum label. -/
theorem dilation_zero_amplitude (Nx : ℕ) (δx T r σ : ℝ) (v : Fin Nx → ℂ) (k : Fin Nx) :
    (dilation Nx δx T r σ *ᵥ flagZero v) (0, k) = (decay Nx δx T r σ k : ℂ) * v k := by
  simp [dilation, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, flagZero, dilationBlock, mul_ite, ite_mul]

/-- The joint Born weight of flag zero, summing over the unobserved momentum label. -/
noncomputable def zeroFlagWeight (Nx : ℕ) (δx T r σ : ℝ) (v : Fin Nx → ℂ) : ℝ :=
  ∑ k : Fin Nx, Complex.normSq ((dilation Nx δx T r σ *ᵥ flagZero v) (0, k))

/-- The two outcomes of the added flag form a normalized measurement on unit input. -/
theorem dilation_flag_weights_sum (Nx : ℕ) (δx T r σ : ℝ) (hT : 0 ≤ T) (hr : 0 ≤ r)
    (v : Fin Nx → ℂ) (hv : ∑ k : Fin Nx, Complex.normSq (v k) = 1) :
    (∑ i : Fin 2, ∑ k : Fin Nx,
      Complex.normSq ((dilation Nx δx T r σ *ᵥ flagZero v) (i, k))) = 1 := by
  calc
    _ = ∑ i : Fin 2 × Fin Nx,
        Complex.normSq ((dilation Nx δx T r σ *ᵥ flagZero v) i) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ i : Fin 2 × Fin Nx, Complex.normSq (flagZero v i) :=
      Qatlib.Foundations.PureStateMath.sum_normSq_mulVec_of_mem_unitaryGroup
        (dilation_unitary Nx δx T r σ hT hr) _
    _ = 1 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simpa [flagZero] using hv

/-- The actual zero-flag measurement weight equals the sum in Eq. (21). -/
theorem zeroFlagWeight_payoff (Nx Nmax : ℕ) (xmax δx K T r σ : ℝ) :
    zeroFlagWeight Nx δx T r σ (fourierPayoff Nx Nmax xmax δx K) =
      postSelectionProbNorm Nx Nmax xmax δx K T r σ := by
  unfold zeroFlagWeight postSelectionProbNorm successProbWith
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  have hnorm : 0 ≤ (Nx : ℝ) * LambdaNorm Nmax xmax δx K := by
    unfold LambdaNorm
    positivity
  have hden : Complex.normSq (Real.sqrt ((Nx : ℝ) * LambdaNorm Nmax xmax δx K) : ℂ) =
      (Nx : ℝ) * LambdaNorm Nmax xmax δx K := by
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hnorm]
  have hdec : Complex.normSq (decay Nx δx T r σ k : ℂ) =
      Real.exp (-2 * T * (σ ^ 2 * momentum Nx δx k ^ 2 / 2 + r)) := by
    rw [Complex.normSq_ofReal, decay, ← Real.exp_add]
    congr 1
    ring
  rw [dilation_zero_amplitude, fourierPayoff, Complex.normSq_mul, Complex.normSq_div, hden, hdec]
  ring

/-- The source zero-mode lower bound (22)–(23) with the normalization in (19). -/
theorem zeroFlagWeight_payoff_lower_bound (Nx Nmax : ℕ) (xmax δx K T r σ : ℝ)
    (hNx : 1 ≤ Nx) (hmax : Nmax ≤ Nx - 1) (hΛ : 0 < LambdaNorm Nmax xmax δx K) :
    Real.exp (-2 * T * r) *
        (4 * gamma0 Nmax xmax δx K / (LambdaNorm Nmax xmax δx K * (Nx : ℝ))) ≤
      zeroFlagWeight Nx δx T r σ (fourierPayoff Nx Nmax xmax δx K) := by
  rw [zeroFlagWeight_payoff, postSelectionProbNorm, successProbWith]
  let term := fun k => Complex.normSq (ampFirst Nmax Nx xmax δx K k +
      ampSecond Nmax Nx xmax δx K k) *
    Real.exp (-2 * T * (σ ^ 2 * momentum Nx δx k ^ 2 / 2 + r))
  have hterm : term 0 ≤ ∑ k ∈ Finset.range Nx, term k :=
    Finset.single_le_sum (f := term)
      (fun _ _ => mul_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le)
      (Finset.mem_range.mpr (by omega))
  have hzero : term 0 = 4 * gamma0 Nmax xmax δx K * Real.exp (-2 * T * r) := by
    simp only [term, ampFirst_zero, ampSecond_zero Nmax Nx hNx hmax, momentum_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, zero_add, ← Complex.ofReal_add,
      Complex.normSq_ofReal, gamma0]
    ring
  have hNx' : (0 : ℝ) < Nx := by exact_mod_cast hNx
  calc
    _ = (1 / ((Nx : ℝ) * LambdaNorm Nmax xmax δx K)) * term 0 := by rw [hzero]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hterm (div_nonneg zero_le_one (mul_nonneg hNx'.le hΛ.le))

end Qatlib.Papers.OptionPricing21
