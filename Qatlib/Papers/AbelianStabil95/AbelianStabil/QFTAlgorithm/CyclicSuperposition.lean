/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicCoherentError
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicReadoutFromBank
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CoherentReadoutInverse
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.FourierConstruct
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Coherent cyclic readout on arbitrary initialized data

[Kitaev1995], Section 5, Theorem 2 and Equation (23). The
Fourier columns span the input register orthonormally. The
same full-register error bound applies to every initialized
input by summing the basis deviations coherently.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- A finite family of coordinate errors with bounded squared norm
gives a squared Hilbert-norm error on any coherent combination. -/
theorem matrix_superposition_error_sq {A I : Type} [Fintype A] [Fintype I]
    (M : Matrix I I ℂ) (x y : A → QState I) (c : A → ℂ) (B : ℝ)
    (h : ∀ a, ∑ i, ‖(M *ᵥ x a) i - y a i‖^2 ≤ B) :
    ∑ i, ‖(M *ᵥ (∑ a, c a • x a)) i - (∑ a, c a • y a) i‖^2 ≤
      (Fintype.card A : ℝ)*B*(∑ a, ‖c a‖^2) := by
  let d (a : A) : QState I := M *ᵥ x a - y a
  have hlin : M *ᵥ (∑ a, c a • x a) - (∑ a, c a • y a) =
      ∑ a, c a • d a := by
    rw [Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
    simp only [Matrix.mulVec_smul, d, smul_sub]
  change ∑ i, ‖(M *ᵥ (∑ a, c a • x a) - (∑ a, c a • y a)) i‖^2 ≤ _
  rw [hlin]
  have hcoord (i : I) : ‖(∑ a, c a • d a) i‖^2 ≤
      (∑ a, ‖c a‖^2) * ∑ a, ‖d a i‖^2 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ ≤ (∑ a, ‖c a * d a i‖)^2 := by
        gcongr
        exact norm_sum_le _ _
      _ = (∑ a, ‖c a‖*‖d a i‖)^2 := by simp only [norm_mul]
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  calc
    _ ≤ ∑ i, (∑ a, ‖c a‖^2) * ∑ a, ‖d a i‖^2 :=
      Finset.sum_le_sum fun i _ => hcoord i
    _ = (∑ a, ‖c a‖^2) * ∑ a, ∑ i, ‖d a i‖^2 := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ ≤ (∑ a, ‖c a‖^2) * ∑ _ : A, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => h a)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

/-- Embed a data and label pair in the source bank with clean
record and exponent wires. -/
def cyclicCleanBankPair (q l s : ℕ) :
    QState (ZMod q × ZMod q) →ₗ[ℂ] QState (TrialBankIndex (ZMod q) l s × ZMod q) where
  toFun v p := v (p.1.1.2,p.2) *
    (if p.1.1.1 = 0 then ∏ j, Qatlib.Foundations.PureStateMath.Ket false (p.1.2 j) else 0)
  map_add' v w := by
    funext p
    simp only [Pi.add_apply, add_mul]
  map_smul' z v := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc]

/-- This two-register embedding gives exactly the initialized
bank used by the source trial theorem. -/
theorem cyclic_clean_bank_pair_tensor {q l s : ℕ} [NeZero q]
    (v : QState (ZMod q)) (a : ZMod q) :
    cyclicCleanBankPair q l s (TensorState v (Ket a)) =
      TensorState (trialBankProductState (l := l) (s := s) v (fun _ => Ket false)) (Ket a) := by
  funext p
  change (v p.1.1.2 * Ket a p.2) *
    (if p.1.1.1 = 0 then ∏ j, Qatlib.Foundations.PureStateMath.Ket false (p.1.2 j) else 0) =
    (if p.1.1.1 = 0 then v p.1.1.2 * ∏ j, Qatlib.Foundations.PureStateMath.Ket false (p.1.2 j) else 0)*Ket a p.2
  split_ifs
  · ring
  · simp

/-- Tensor a state with a fixed second factor, retaining linearity
on the first factor. -/
def tensorFixedSecond {I J : Type} (v : QState J) : QState I →ₗ[ℂ] QState (I × J) where
  toFun u := TensorState u v
  map_add' u w := by
    funext p
    simp only [TensorState, Pi.add_apply, add_mul]
  map_smul' c u := by
    funext p
    simp only [TensorState, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc]

/-- The source Fourier operator with positive cyclic character labels. -/
def cyclicFourierMatrix (q : ℕ) [NeZero q] : Matrix (ZMod q) (ZMod q) ℂ :=
  characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv

/-- The full compute, copy and uncompute word on the source cyclic
shift is an exact unitary, including its work and output registers. -/
theorem cyclic_coherent_readout_unitary (q n s : ℕ) [NeZero q] :
    cyclicCoherentReadoutMatrix q n s ∈
      Matrix.unitaryGroup (TrialBankIndex (ZMod q) ((2*n-2)+1) s × ZMod q) ℂ := by
  unfold cyclicCoherentReadoutMatrix
  exact coherent_trial_readout_unitary _ (cyclic_shift_matrix_unitary q) _ _

/-- Equation (23) gives the ideal coherent label action on an arbitrary
data input by its coefficients in the orthonormal Fourier basis. -/
def cyclicIdealLabelAction {q : ℕ} [NeZero q] (l s : ℕ) (x : QState (ZMod q)) :
    QState (TrialBankIndex (ZMod q) l s × ZMod q) :=
  ∑ a, ((cyclicFourierMatrix q)ᴴ *ᵥ x) a •
    cyclicCleanBankPair q l s (TensorState (fun j => cyclicFourierMatrix q j a) (Ket a))

/-- Equation (23)'s actual readout has squared error at most
`2*q*ε` times the data's squared Hilbert norm. The expression
covers every coherent data amplitude vector with clean ancillas. -/
theorem cyclic_coherent_readout_general_error {q : ℕ} [NeZero q]
    (n : ℕ) (hn : 0 < n) (hq : q ≤ 2^n) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (x : QState (ZMod q)) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let x₀ := cyclicCleanBankPair q l s (TensorState x (Ket (0 : ZMod q)))
    ∑ i, ‖(cyclicCoherentReadoutMatrix q n s *ᵥ x₀) i -
      cyclicIdealLabelAction l s x i‖^2 ≤ (q : ℝ)*(2*ε)*(∑ a, ‖x a‖^2) := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let F := cyclicFourierMatrix q
  let c := Fᴴ *ᵥ x
  let φ : ZMod q → QState (ZMod q) := fun a j => F j a
  let A := (cyclicCleanBankPair q l s).comp (tensorFixedSecond (Ket (0 : ZMod q)))
  let L : ZMod q → QState (TrialBankIndex (ZMod q) l s × ZMod q) := fun a => A (φ a)
  let R : ZMod q → QState (TrialBankIndex (ZMod q) l s × ZMod q) :=
    fun a => cyclicCleanBankPair q l s (TensorState (φ a) (Ket a))
  have hF : F ∈ Matrix.unitaryGroup (ZMod q) ℂ := characterQFT_unitary _ _
  have hF' : Fᴴ ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hF
  have hnorm : ∑ a, ‖c a‖^2 = ∑ a, ‖x a‖^2 := by
    change ∑ a, ‖(Fᴴ *ᵥ x) a‖^2 = _
    simpa only [Complex.normSq_eq_norm_sq] using
      sum_normSq_mulVec_of_mem_unitaryGroup hF' x
  have hx : x = ∑ a, c a • φ a := by
    have he : F*Fᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hF
    have hh : F *ᵥ c = x := by
      change F *ᵥ (Fᴴ *ᵥ x) = _
      rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec]
    have hcol (a : ZMod q) : F *ᵥ Ket a = φ a := characterQFT_mulVec_ket _ a
    calc
      _ = F *ᵥ c := hh.symm
      _ = ∑ a, c a • φ a := by
        conv_lhs => arg 2; rw [state_ket_expansion c]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hcol]
  have hAx : A x = ∑ a, c a • L a := calc
    _ = A (∑ a, c a • φ a) := congrArg A hx
    _ = _ := by simp only [map_sum, map_smul, L]
  have hB (a : ZMod q) :
      ∑ i, ‖(cyclicCoherentReadoutMatrix q n s *ᵥ L a) i - R a i‖^2 ≤ 2*ε := by
    change ∑ i, ‖(cyclicCoherentReadoutMatrix q n s *ᵥ
      cyclicCleanBankPair q l s (TensorState (φ a) (Ket (0 : ZMod q)))) i -
      cyclicCleanBankPair q l s (TensorState (φ a) (Ket a)) i‖^2 ≤ 2*ε
    simp only [cyclic_clean_bank_pair_tensor]
    exact cyclic_coherent_readout_basis_error n hn hq ε hε hε₁ a
  change ∑ i, ‖(cyclicCoherentReadoutMatrix q n s *ᵥ A x) i -
    (∑ a, c a • R a) i‖^2 ≤ (q : ℝ)*(2*ε)*(∑ a, ‖x a‖^2)
  rw [hAx, ← hnorm]
  simpa only [ZMod.card] using
    matrix_superposition_error_sq (cyclicCoherentReadoutMatrix q n s) L R c (2*ε) hB

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
