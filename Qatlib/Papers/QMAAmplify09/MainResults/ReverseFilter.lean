/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.PhaseEstimation
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Papers.QMAAmplify09.MainResults.FilterWitness

@[expose] public section

/-!
# Reverse phase-estimation filtering on the exact grid

The reverse of the phase-estimation prefix in [NagajWocjanZhang2009], Section 4,
applies adjoint controlled powers followed by inverse Fourier preparation.
For a finite sum of unitary eigenvectors with exact grid phases, the zero-clock
branch keeps precisely the terms with the chosen phase. The clock outcome has
Born weight equal to the squared norm of that retained state.

The positive Fourier phase convention of the circuit corresponds to negating
the label in the normalized modular Fourier filter state.
-/

set_option autoImplicit false

noncomputable section

open Matrix Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.QMAAmplify09.MainResults.FilterWitness
open scoped BigOperators

namespace Qatlib.Papers.QMAAmplify09.MainResults

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The clock state agrees with the normalized modular filter at the opposite Fourier label. -/
theorem phase_state_eq_normalized_filter {M : ℕ} [NeZero M] (m a : Fin M) :
    PhaseState M m.val a = normFilterState (-(m.val : ZMod M)) (a.val : ZMod M) := by
  have hcast : (((m.val : ℤ) * (a.val : ℤ) : ℤ) : ZMod M) =
      (m.val : ZMod M) * (a.val : ZMod M) := by push_cast; rfl
  have hchar :
      ZMod.stdAddChar ((m.val : ZMod M) * (a.val : ZMod M)) =
        primRoot M ^ ((m.val : ℤ) * (a.val : ℤ)) := by
    rw [← hcast, ZMod.stdAddChar_coe, primRoot_zpow_eq_exp]
    congr 1
    push_cast
    ring
  rw [phaseState_apply, normFilterState, Pi.smul_apply, smul_eq_mul,
    filterState_apply, neg_mul, neg_neg, hchar]

/-- Reverse the controlled-power and Fourier-preparation gates on a phase and system register. -/
def reverseFilterPrefix (U : Matrix I I ℂ) (M : ℕ) : Circuit (Fin M × I) :=
  [Step.gate (ControlledPowers U M)ᴴ, Step.gate (TensorGate (QFTMatrix M)ᴴ (1 : Matrix I I ℂ))]

/-- The reverse prefix contains two matrix gates, with the controlled powers kept as one gate. -/
theorem reverse_filter_prefix_gate_count (U : Matrix I I ℂ) (M : ℕ) :
    GateCount (reverseFilterPrefix U M) = 2 := rfl

/-- Both gates of the reverse prefix are unitary for a unitary device and a nonempty clock. -/
theorem reverse_filter_prefix_unitary {M : ℕ} (hM : 0 < M) {U : Matrix I I ℂ}
    (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    IsUnitaryCircuit (reverseFilterPrefix U M) := by
  have hp : (ControlledPowers U M)ᴴ ∈ Matrix.unitaryGroup (Fin M × I) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Unitary.star_mem (controlledPowers_unitary (M := M) U hU)
  have hQ : (QFTMatrix M)ᴴ ∈ Matrix.unitaryGroup (Fin M) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem (qftMatrix_unitary hM)
  simpa only [reverseFilterPrefix, isUnitaryCircuit_gate, isUnitaryCircuit_nil, and_true] using
    And.intro hp (tensorGate_unitary hQ (Submonoid.one_mem (Matrix.unitaryGroup I ℂ)))

/-- Adjoint controlled powers shift the frequency of the supplied Fourier clock by the negative
of the system eigenphase. -/
private theorem reverse_filter_shift {M : ℕ} (U : Matrix I I ℂ) (hU : Uᴴ * U = 1)
    (m k : Fin M) (ψ : QState I) (hψ : U *ᵥ ψ = (primRoot M ^ (k.val : ℤ)) • ψ) :
    ApplyGate (ControlledPowers U M)ᴴ (TensorState (PhaseState M m.val) ψ) =
      TensorState (fun a => (Real.sqrt (M : ℝ) : ℂ)⁻¹ *
        primRoot M ^ (((m.val : ℤ) - (k.val : ℤ)) * (a.val : ℤ))) ψ := by
  have hpow (a : Fin M) :
      (U ^ a.val)ᴴ *ᵥ ψ = (primRoot M ^ ((k.val : ℤ) * (a.val : ℤ)))⁻¹ • ψ := by
    have hi := conjTranspose_mul_self_pow U hU a.val
    have he := mulVec_pow_of_eigen hψ a.val
    have heigenvalue : (primRoot M ^ (k.val : ℤ)) ^ a.val =
        primRoot M ^ ((k.val : ℤ) * (a.val : ℤ)) := by
      rw [_root_.zpow_mul]
      simp only [zpow_natCast]
    rw [heigenvalue] at he
    have hh := congrArg (fun A => A *ᵥ ψ) hi
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, he, Matrix.mulVec_smul] at hh
    calc
      (U ^ a.val)ᴴ *ᵥ ψ =
          (primRoot M ^ ((k.val : ℤ) * (a.val : ℤ)))⁻¹ •
            ((primRoot M ^ ((k.val : ℤ) * (a.val : ℤ))) • ((U ^ a.val)ᴴ *ᵥ ψ)) := by
        rw [smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ (primRoot_ne_zero M)), one_smul]
      _ = _ := congrArg
        (fun v : QState I => (primRoot M ^ ((k.val : ℤ) * (a.val : ℤ)))⁻¹ • v) hh
  funext p
  obtain ⟨a, i⟩ := p
  simp only [ApplyGate, Matrix.mulVec, dotProduct, ControlledPowers,
    Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, TensorState]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true]
    have hsum :
        (∑ j : I, (star ((U ^ a.val) j i)) * (PhaseState M m.val a * ψ j)) =
          PhaseState M m.val a * ((U ^ a.val)ᴴ *ᵥ ψ) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hpow, Pi.smul_apply, smul_eq_mul, phaseState_apply]
    calc
      _ = (Real.sqrt (M : ℝ) : ℂ)⁻¹ *
          (primRoot M ^ ((m.val : ℤ) * (a.val : ℤ)) *
            (primRoot M ^ ((k.val : ℤ) * (a.val : ℤ)))⁻¹) * ψ i := by ring
      _ = _ := by
        rw [← _root_.zpow_neg, ← zpow_add₀ (primRoot_ne_zero M)]
        rw [show (m.val : ℤ) * a.val + -((k.val : ℤ) * a.val) =
          ((m.val : ℤ) - k.val) * a.val by ring]
  · intro b _ hb
    simp [hb]
  · simp

/-- The inverse Fourier transform's zero component detects equality of the two clock labels. -/
private theorem reverse_filter_fourier_zero {M : ℕ} (hM : 0 < M) (m k : Fin M) :
    ApplyGate (QFTMatrix M)ᴴ (fun a => (Real.sqrt (M : ℝ) : ℂ)⁻¹ *
      primRoot M ^ (((m.val : ℤ) - (k.val : ℤ)) * (a.val : ℤ))) ⟨0, hM⟩ =
      if m = k then 1 else 0 := by
  have hentry (a : Fin M) :
      (QFTMatrix M)ᴴ (⟨0, hM⟩ : Fin M) a = (Real.sqrt (M : ℝ) : ℂ)⁻¹ := by
    simp [Matrix.conjTranspose_apply, qftMatrix_apply, RCLike.star_def, Complex.conj_ofReal]
  have hterm (a : Fin M) :
      (QFTMatrix M)ᴴ (⟨0, hM⟩ : Fin M) a *
          ((Real.sqrt (M : ℝ) : ℂ)⁻¹ *
            primRoot M ^ (((m.val : ℤ) - (k.val : ℤ)) * (a.val : ℤ))) =
        (M : ℂ)⁻¹ * primRoot M ^ (((m.val : ℤ) - (k.val : ℤ)) * (a.val : ℤ)) := by
    rw [hentry, ← mul_assoc, inv_sqrt_mul_inv_sqrt hM]
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.mul_sum]
  by_cases hmk : m = k
  · subst k
    rw [ite_eq_left rfl, sub_self, sum_primRoot_zpow_of_dvd hM (Int.dvd_zero _),
      inv_mul_cancel₀ (by exact_mod_cast hM.ne')]
  · have hndvd : ¬ (M : ℤ) ∣ ((m.val : ℤ) - (k.val : ℤ)) := by
      intro hd
      have hm : (m.val : ℤ) < (M : ℤ) := by exact_mod_cast m.isLt
      have hk : (k.val : ℤ) < (M : ℤ) := by exact_mod_cast k.isLt
      have habs : |((m.val : ℤ) - (k.val : ℤ))| < (M : ℤ) :=
        abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      have hnz : (m.val : ℤ) - (k.val : ℤ) ≠ 0 := by
        intro h
        exact hmk (Fin.ext (by omega))
      have hbound : (M : ℤ) ≤ |((m.val : ℤ) - (k.val : ℤ))| :=
        Int.le_abs_of_dvd hnz hd
      omega
    rw [ite_eq_right hmk, sum_primRoot_zpow hM hndvd, mul_zero]

/-- A grid eigenvector contributes its original amplitude to the zero-clock branch exactly when
its phase matches the supplied Fourier clock. -/
theorem reverse_filter_zero_clock_eigen {M : ℕ} (hM : 0 < M) (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (m k : Fin M) (ψ : QState I)
    (hψ : U *ᵥ ψ = (primRoot M ^ (k.val : ℤ)) • ψ) (i : I) :
    Run 1 (reverseFilterPrefix U M) (TensorState (PhaseState M m.val) ψ)
        (⟨0, hM⟩, i) = if m = k then ψ i else 0 := by
  have hunit := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.star_eq_conjTranspose] at hunit
  simp only [reverseFilterPrefix, Run]
  rw [reverse_filter_shift U hunit m k ψ hψ, applyGate_tensorGate, applyGate_one]
  simp only [TensorState]
  rw [reverse_filter_fourier_zero hM m k]
  split_ifs <;> simp

/-- Zero-clock postselection retains precisely the components with the selected grid phase;
its Born weight is the squared norm of the retained system vector. This is the exact-grid
filter in [NagajWocjanZhang2009], Section 4. -/
theorem reverse_filter_grid_postselection {M : ℕ} (hM : 0 < M)
    {J : Type*} [Fintype J] (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (m : Fin M)
    (label : J → Fin M) (ψ : J → QState I) (c : J → ℂ)
    (hψ : ∀ j, U *ᵥ ψ j = (primRoot M ^ ((label j).val : ℤ)) • ψ j) :
    let started := ∑ j, c j • TensorState (PhaseState M m.val) (ψ j)
    let out := Run 1 (reverseFilterPrefix U M) started
    let retained : QState I := ∑ j, if m = label j then c j • ψ j else 0
    (∀ i, out (⟨0, hM⟩, i) = retained i) ∧
      MeasureProb out ({⟨0, hM⟩} ×ˢ (Finset.univ : Finset I)) = ∑ i, ‖retained i‖ ^ 2 := by
  dsimp only
  have hrun (A : Matrix (Fin M × I) (Fin M × I) ℂ)
      (f : J → QState (Fin M × I)) :
      ApplyGate A (∑ j, c j • f j) = ∑ j, c j • ApplyGate A (f j) := by
    unfold ApplyGate
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  have hpoint (i : I) :
      Run 1 (reverseFilterPrefix U M) (∑ j, c j • TensorState (PhaseState M m.val) (ψ j))
          (⟨0, hM⟩, i) = (∑ j, if m = label j then c j • ψ j else 0 : QState I) i := by
    have ha :
        Run 1 (reverseFilterPrefix U M) (∑ j, c j • TensorState (PhaseState M m.val) (ψ j)) =
          ∑ j, c j • Run 1 (reverseFilterPrefix U M) (TensorState (PhaseState M m.val) (ψ j)) := by
      simp only [reverseFilterPrefix, Run, hrun]
    rw [ha, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, reverse_filter_zero_clock_eigen hM U hU m (label j) (ψ j) (hψ j) i]
    split_ifs <;> simp
  refine ⟨hpoint, ?_⟩
  unfold MeasureProb
  rw [Finset.sum_product, Finset.sum_singleton]
  simp only [BornProb, hpoint]

end Qatlib.Papers.QMAAmplify09.MainResults
