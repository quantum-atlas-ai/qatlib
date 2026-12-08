/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicSuperposition
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicPreparedOperation

@[expose] public section

/-!
# Coherent cyclic Fourier transform at fixed modulus

[Kitaev1995], Section 5, Theorem 2 and Equations (23)–(25).
The source binary copies and addressed preparation give a
Fourier state with its matching basis label. The inverse of
the coherent trial readout erases that label to the prescribed
tolerance on arbitrary data states. The label copying subroutine
inside the readout is modeled by its exact reversible permutation.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The linear action of Equation (25) with its work registers initially clear. -/
def cyclicFixedFourierRun {q n : ℕ} [NeZero q] (h : q ≤ 2^n) (s : ℕ) :
    QState (ZMod q) →ₗ[ℂ] QState (TrialBankIndex (ZMod q) ((2*n-2)+1) s × ZMod q) :=
  ((cyclicCoherentReadoutMatrix q n s)ᴴ).mulVecLin.comp
    ((cyclicCleanBankPair q ((2*n-2)+1) s).comp (cyclicPreparedPair h))

/-- The source positive Fourier transform with its work and label registers clear. -/
def cyclicFixedFourierTarget (q n s : ℕ) [NeZero q] :
    QState (ZMod q) →ₗ[ℂ] QState (TrialBankIndex (ZMod q) ((2*n-2)+1) s × ZMod q) :=
  (cyclicCleanBankPair q ((2*n-2)+1) s).comp
    ((tensorFixedSecond (Ket (0 : ZMod q))).comp (cyclicFourierMatrix q).mulVecLin)

/-- The source sequence has squared error at most twice the
trial failure probability on each initialized computational ket. -/
theorem cyclic_fixed_fourier_basis_error {q n : ℕ} [NeZero q]
    (hn : 0 < n) (hq : q ≤ 2^n) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (a : ZMod q) :
    let s := multiscalePhaseSamples ((2*n-2)+1) ε
    ∑ i, ‖(cyclicFixedFourierRun hq s (Ket a)) i -
      (cyclicFixedFourierTarget q n s (Ket a)) i‖^2 ≤ 2*ε := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let φ : QState (ZMod q) := fun j => cyclicFourierMatrix q j a
  let U := cyclicCoherentReadoutMatrix q n s
  let x := cyclicCleanBankPair q l s (TensorState φ (Ket (0 : ZMod q)))
  let y := cyclicCleanBankPair q l s (TensorState φ (Ket a))
  have hF : cyclicFourierMatrix q *ᵥ Ket a = φ :=
    characterQFT_mulVec_ket _ a
  have hr : cyclicFixedFourierRun hq s (Ket a) = Uᴴ *ᵥ y := by
    change Uᴴ *ᵥ cyclicCleanBankPair q l s (cyclicPreparedPair hq (Ket a)) = _
    rw [cyclic_prepared_pair_on_ket]
    rfl
  have ht : cyclicFixedFourierTarget q n s (Ket a) = x := by
    change cyclicCleanBankPair q l s
      (TensorState (cyclicFourierMatrix q *ᵥ Ket a) (Ket (0 : ZMod q))) = _
    rw [hF]
  change ∑ i, ‖(cyclicFixedFourierRun hq s (Ket a)) i -
    (cyclicFixedFourierTarget q n s (Ket a)) i‖^2 ≤ 2*ε
  rw [hr, ht, coherent_readout_inverse_error_sq U (cyclic_coherent_readout_unitary q n s)]
  simp only [x, y, cyclic_clean_bank_pair_tensor]
  exact cyclic_coherent_readout_basis_error n hn hq ε hε hε₁ a

/-- The full compute, prepare and uncompute sequence implements the
positive cyclic Fourier transform with squared error at most
`2*q*ε` times the input's squared Hilbert norm. The claim includes
all work and label components of the output. -/
theorem cyclic_fixed_fourier_general_error {q n : ℕ} [NeZero q]
    (hn : 0 < n) (hq : q ≤ 2^n) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (v : QState (ZMod q)) :
    let s := multiscalePhaseSamples ((2*n-2)+1) ε
    ∑ i, ‖(cyclicFixedFourierRun hq s v) i -
      (cyclicFixedFourierTarget q n s v) i‖^2 ≤ (q : ℝ)*(2*ε)*(∑ a, ‖v a‖^2) := by
  let s := multiscalePhaseSamples ((2*n-2)+1) ε
  let A := cyclicFixedFourierRun hq s
  let B := cyclicFixedFourierTarget q n s
  have h₁ : A v = ∑ a, v a • A (Ket a) := calc
    _ = A (∑ a, v a • Ket a) := congrArg A (state_ket_expansion v)
    _ = _ := by simp only [map_sum, map_smul]
  have h₂ : B v = ∑ a, v a • B (Ket a) := calc
    _ = B (∑ a, v a • Ket a) := congrArg B (state_ket_expansion v)
    _ = _ := by simp only [map_sum, map_smul]
  have h (a : ZMod q) : ∑ i, ‖(1 *ᵥ A (Ket a)) i - B (Ket a) i‖^2 ≤ 2*ε := by
    rw [Matrix.one_mulVec]
    exact cyclic_fixed_fourier_basis_error hn hq ε hε hε₁ a
  change ∑ i, ‖A v i - B v i‖^2 ≤ _
  rw [h₁, h₂]
  simpa only [Matrix.one_mulVec, ZMod.card] using
    matrix_superposition_error_sq 1 (fun a => A (Ket a)) (fun a => B (Ket a)) v (2*ε) h

/-- A single precision depending only on the width and error target
suffices for every positive fixed modulus that fits the register. -/
theorem cyclic_fixed_fourier_uniform_tolerance {q n : ℕ} [NeZero q]
    (hn : 0 < n) (hq : q ≤ 2^n) (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1)
    (v : QState (ZMod q)) :
    let s := multiscalePhaseSamples ((2*n-2)+1) (cyclicTrialTolerance n η)
    ∑ i, ‖(cyclicFixedFourierRun hq s v) i -
      (cyclicFixedFourierTarget q n s v) i‖^2 ≤ η^2*(∑ a, ‖v a‖^2) := by
  let ε := cyclicTrialTolerance n η
  obtain ⟨hε,hε₁,htol⟩ := cyclic_trial_tolerance_spec hq η hη hη₁
  have h0 : 0 ≤ (q : ℝ)*ε := mul_nonneg (Nat.cast_nonneg q) hε.le
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*Real.sqrt ((q : ℝ)*ε)) htol 2
  rw [mul_pow,Real.sq_sqrt h0] at hs
  have hsc : (q : ℝ)*(2*ε) ≤ η^2 := by nlinarith only [hs,h0]
  exact (cyclic_fixed_fourier_general_error hn hq ε hε hε₁ v).trans
    (mul_le_mul_of_nonneg_right hsc (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
