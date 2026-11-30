/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoncommGibbs23.MainResults.Coherent
public import Qatlib.Papers.NoncommGibbs23.MainResults.DetailedBalance
public import Qatlib.Papers.NoncommGibbs23.MainResults.GaussianAlgebra
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Stationarity of the energy-domain Gibbs generator

This module assembles the transition, decay and coherent terms of
[ChenKastoryanoGilyen2023], Corollary II.2, using the sign of Eq. (2.5) in
[arXiv:2311.09207v2](https://arxiv.org/abs/2311.09207v2). It proves stationarity
using the actual Hilbert–Schmidt adjoint and its vanishing on the identity.
The spectral resolution into Bohr components and the modular relation with the
Gibbs reference matrix are assumed. The Gaussian specialization uses the
closed-form coefficients, and the Metropolis filter is outside this module.
-/

set_option autoImplicit false

namespace Qatlib.Papers.NoncommGibbs23.MainResults

open Qatlib.Papers.NoncommGibbs23.MainResults Matrix
open scoped BigOperators

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- A frequency-pair contribution to the decay operator `αᵢⱼ Aⱼ† Aᵢ`. -/
noncomputable def decayPair (d : BohrJumpData D ι) (p : ι × ι) : Operator D :=
  d.α p.1 p.2 • ((d.A p.2)ᴴ * d.A p.1)

/-- The coherent correction of Eq. (2.5), using the Bohr difference `νᵢ − νⱼ`
and the scalar `i tanh(β(νᵢ − νⱼ)/4)/2`. -/
noncomputable def bohrCoherentCorrection (β : ℝ) (d : BohrJumpData D ι) : Operator D :=
  coherentB β (fun p : ι × ι => d.ν p.1 - d.ν p.2) (decayPair d)

omit [Fintype ι] in
/-- Swapping the two Bohr indices takes the adjoint of the decay summand. -/
private theorem decayPair_swap (d : BohrJumpData D ι) (hα : BohrCoeffHermitian d)
    (p : ι × ι) : decayPair d p.swap = (decayPair d p)ᴴ := by
  simp [decayPair, Matrix.conjTranspose_mul, hα p.1 p.2]

/-- Summing the pair-indexed decay summands recovers the public decay operator. -/
private theorem totalR_decayPair (d : BohrJumpData D ι) :
    totalR (decayPair d) = decayOperator d := by
  simp only [totalR, decayPair, decayOperator, Fintype.sum_prod_type]

/-- The full decay operator is Hermitian when the coefficient matrix is Hermitian. -/
private theorem decay_hermitian (d : BohrJumpData D ι) (hα : BohrCoeffHermitian d) :
    (decayOperator d)ᴴ = decayOperator d := by
  rw [← totalR_decayPair, totalR, Matrix.conjTranspose_sum]
  simpa only [Equiv.prodComm_apply, ← decayPair_swap d hα] using
    (Equiv.sum_comp (Equiv.prodComm ι ι) (decayPair d))

/-- The real odd hyperbolic tangent and the imaginary prefactor make the
coherent correction Hermitian under index interchange. -/
private theorem coherent_hermitian (β : ℝ) (d : BohrJumpData D ι)
    (hα : BohrCoeffHermitian d) :
    (bohrCoherentCorrection β d)ᴴ = bohrCoherentCorrection β d := by
  unfold bohrCoherentCorrection coherentB
  rw [Matrix.conjTranspose_sum]
  calc
    _ = ∑ p : ι × ι, ((Complex.I / 2) *
          (Real.tanh (β * (d.ν p.swap.1 - d.ν p.swap.2) / 4) : ℂ)) •
          decayPair d p.swap := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.conjTranspose_smul, ← decayPair_swap d hα]
      change _ = ((Complex.I / 2) *
        (Real.tanh (β * (d.ν p.2 - d.ν p.1) / 4) : ℂ)) • decayPair d p.swap
      rw [show β * (d.ν p.2 - d.ν p.1) / 4 = -(β * (d.ν p.1 - d.ν p.2) / 4)
        by ring, Real.tanh_neg, Complex.ofReal_neg]
      simp only [Complex.star_def, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat, neg_div, neg_mul, mul_neg, neg_smul]
    _ = _ := by
      simpa only [Equiv.prodComm_apply] using
        Equiv.sum_comp (Equiv.prodComm ι ι)
          (fun p : ι × ι => ((Complex.I / 2) *
            (Real.tanh (β * (d.ν p.1 - d.ν p.2) / 4) : ℂ)) • decayPair d p)

/-- The adjoint of `X ↦ A X B†` in the trace pairing is `Y ↦ A† Y B`. -/
private theorem hs_pair_sandwich (A B X Y : Operator D) :
    hsPair (A * X * Bᴴ) Y = hsPair X (Aᴴ * Y * B) := by
  simp only [hsPair, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [show B * (Xᴴ * Aᴴ) * Y = B * (Xᴴ * (Aᴴ * Y)) by noncomm_ring,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The displayed adjoint of the Bohr generator is its Hilbert–Schmidt
adjoint. Consequently the adjoint's action on the identity certifies trace preservation. -/
theorem bohr_lindbladian_adjoint (d : BohrJumpData D ι) (hα : BohrCoeffHermitian d)
    (B : Operator D) (hB : Bᴴ = B) :
    IsHSAdjoint (bohrLindbladian d B) (bohrLindbladianAdjoint d B) ∧
      bohrLindbladianAdjoint d B 1 = 0 := by
  constructor
  · intro X Y
    have hT : hsPair (transitionSuper d X) Y = hsPair X (transitionAdjoint d Y) := by
      simp only [hsPair, transitionSuper, transitionAdjoint, Matrix.conjTranspose_sum,
        Finset.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show d.A j * (Xᴴ * (d.A i)ᴴ) * Y = d.A j * (Xᴴ * ((d.A i)ᴴ * Y)) by noncomm_ring,
        Matrix.trace_mul_comm, Matrix.mul_assoc]
    have left (A : Operator D) (hA : Aᴴ = A) : hsPair (A * X) Y = hsPair X (A * Y) := by
      simpa only [Matrix.conjTranspose_one, Matrix.mul_one, hA] using hs_pair_sandwich A 1 X Y
    have right (A : Operator D) (hA : Aᴴ = A) : hsPair (X * A) Y = hsPair X (Y * A) := by
      simpa only [Matrix.conjTranspose_one, Matrix.one_mul, hA] using hs_pair_sandwich 1 A X Y
    have addLeft (U V : Operator D) : hsPair (U + V) Y = hsPair U Y + hsPair V Y := by
      simp only [hsPair, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
    have subLeft (U V : Operator D) : hsPair (U - V) Y = hsPair U Y - hsPair V Y := by
      simp only [hsPair, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
    have smulLeft (z : ℂ) (U : Operator D) : hsPair (z • U) Y = star z * hsPair U Y := by
      simp [hsPair, Matrix.trace_smul, smul_eq_mul]
    rw [bohrLindbladian, bohrLindbladianAdjoint]
    simp only [commutatorSuper, coherentSuperDag, decaySuper, addLeft, subLeft, smulLeft, hT,
      left B hB, right B hB, left _ (decay_hermitian d hα), right _ (decay_hermitian d hα),
      star_neg, Complex.star_def, Complex.conj_I, neg_neg, map_div₀, map_one, map_ofNat]
    simp only [hsPair, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  · have ht : transitionAdjoint d 1 = decayOperator d := by
      have hα' : ∀ i j, star (d.α i j) = d.α j i := hα
      simp only [transitionAdjoint, decayOperator, Matrix.mul_one, hα']
      exact Finset.sum_comm
    rw [bohrLindbladianAdjoint, ht]
    simp only [coherentSuperDag, decaySuper, Matrix.mul_one, Matrix.one_mul, sub_self,
      smul_zero, zero_add]
    module

/-- With skew-symmetric Hermitian coefficients and modular Bohr jumps, the
energy-domain generator with the coherent correction satisfies exact KMS
detailed balance and annihilates the reference state. -/
theorem bohr_detailed_balance_and_stationary {β : ℝ} {ρ r rInv : Operator D}
    (d : BohrJumpData D ι) (hr : rᴴ = r) (hi : rInvᴴ = rInv)
    (hri : r * rInv = 1) (hir : rInv * r = 1) (hρ : r * r = ρ)
    (hmod : BohrModularEigen β r rInv d) (hskew : BohrSkewSymmetry β d)
    (hα : BohrCoeffHermitian d) :
    IsRhoDetailedBalanced ρ r rInv (bohrLindbladian d (bohrCoherentCorrection β d))
      (bohrLindbladianAdjoint d (bohrCoherentCorrection β d)) ∧
    bohrLindbladian d (bohrCoherentCorrection β d) ρ = 0 ∧
    IsHSAdjoint (bohrLindbladian d (bohrCoherentCorrection β d))
      (bohrLindbladianAdjoint d (bohrCoherentCorrection β d)) ∧
    bohrLindbladianAdjoint d (bohrCoherentCorrection β d) 1 = 0 := by
  have hpair (p : ι × ι) : rInv * decayPair d p * r =
      (Real.exp (β * (d.ν p.1 - d.ν p.2) / 2) : ℂ) • decayPair d p := by
    have hadj := hmod (d.star p.2)
    rw [d.A_star, d.ν_star] at hadj
    unfold decayPair
    rw [Matrix.mul_smul, Matrix.smul_mul,
      show rInv * ((d.A p.2)ᴴ * d.A p.1) * r =
        (rInv * (d.A p.2)ᴴ * r) * (rInv * d.A p.1 * r) by
          symm
          calc
            _ = rInv * (d.A p.2)ᴴ * (r * rInv) * d.A p.1 * r := by noncomm_ring
            _ = _ := by rw [hri, Matrix.mul_one]; noncomm_ring,
      hadj, hmod p.1, Matrix.smul_mul, Matrix.mul_smul]
    conv_lhs =>
      arg 2
      rw [smul_smul, exp_half_add, show -d.ν p.2 + d.ν p.1 = d.ν p.1 - d.ν p.2 by ring]
    simp only [smul_smul, mul_comm]
  have hc := lemmaII1_coherentTerm (decayPair d) (fun p => d.ν p.1 - d.ν p.2)
    Prod.swap (fun _ => rfl) (decayPair_swap d hα) (fun p => by simp)
    hri hir hρ hr hi hpair
  have ht := propositionII2_energyDomainDB d hr hi hmod hskew hα
  have hdb : IsRhoDetailedBalanced ρ r rInv (bohrLindbladian d (bohrCoherentCorrection β d))
      (bohrLindbladianAdjoint d (bohrCoherentCorrection β d)) := by
    refine ⟨hri, hir, hρ, fun X => ?_⟩
    have hs := hc X
    change rInv * combinedSuper (bohrCoherentCorrection β d) (totalR (decayPair d))
      (gammaRho r X) * rInv =
        combinedSuperDag (bohrCoherentCorrection β d) (totalR (decayPair d)) X at hs
    simp only [totalR_decayPair, combinedSuper, combinedSuperDag, coherentSuper, decaySuperFrom,
      Matrix.mul_add, Matrix.add_mul] at hs
    simp only [bohrLindbladian, bohrLindbladianAdjoint, decaySuper, Matrix.mul_add, Matrix.add_mul]
    rw [ht X]
    calc
      _ = (coherentSuperDag (bohrCoherentCorrection β d) X +
          (-(1 / 2 : ℂ)) • (decayOperator d * X + X * decayOperator d)) +
          transitionAdjoint d X := by abel
      _ = _ := by rw [← hs]; abel
  have hadj := bohr_lindbladian_adjoint d hα _ (coherent_hermitian β d hα)
  exact ⟨hdb, propositionII1_fixedPoint hdb hadj.2, hadj⟩

/-- At positive temperature parameter `β`, the closed-form Gaussian
coefficients with all three filter parameters `1/β` give exact detailed balance
and stationarity, for any adjoint-paired jumps obeying the modular relation. -/
theorem gaussian_bohr_detailed_balance_and_stationary {β : ℝ} {ρ r rInv : Operator D}
    (hβ : 0 < β) (d : BohrJumpData D ι) (hr : rᴴ = r) (hi : rInvᴴ = rInv)
    (hri : r * rInv = 1) (hir : rInv * r = 1) (hρ : r * r = ρ)
    (hmod : BohrModularEigen β r rInv d)
    (hcoeff : ∀ i j, d.α i j = (gaussianCoeff (1 / β) (1 / β) (1 / β) (d.ν i) (d.ν j) : ℂ)) :
    IsRhoDetailedBalanced ρ r rInv (bohrLindbladian d (bohrCoherentCorrection β d))
      (bohrLindbladianAdjoint d (bohrCoherentCorrection β d)) ∧
    bohrLindbladian d (bohrCoherentCorrection β d) ρ = 0 ∧
    IsHSAdjoint (bohrLindbladian d (bohrCoherentCorrection β d))
      (bohrLindbladianAdjoint d (bohrCoherentCorrection β d)) ∧
    bohrLindbladianAdjoint d (bohrCoherentCorrection β d) 1 = 0 := by
  have hσ : 0 < 1 / β := one_div_pos.mpr hβ
  have htemp : gaussianBeta (1 / β) (1 / β) (1 / β) = β := by
    unfold gaussianBeta
    field_simp [hβ.ne']
    ring
  apply bohr_detailed_balance_and_stationary d hr hi hri hir hρ hmod
  · intro i j
    rw [hcoeff, hcoeff, d.ν_star, d.ν_star, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by
      simpa only [htemp] using lemmaII2_skewSymmetry (1 / β) (1 / β) (1 / β)
        (d.ν i) (d.ν j) hσ hσ)
  · intro i j
    rw [hcoeff, hcoeff, Complex.star_def, Complex.conj_ofReal]
    congr 1
    unfold gaussianCoeff
    rw [show d.ν i + d.ν j = d.ν j + d.ν i by ring,
      show (d.ν i - d.ν j) ^ 2 = (d.ν j - d.ν i) ^ 2 by ring]

end Qatlib.Papers.NoncommGibbs23.MainResults
