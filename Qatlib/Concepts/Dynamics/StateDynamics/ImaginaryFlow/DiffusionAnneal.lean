/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Qatlib.Concepts.Dynamics.StateDynamics.ImaginaryFlow.Continuum
public import Qatlib.Concepts.Dynamics.StateDynamics.ImaginaryFlow.GroundLimit.SpectralDamping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Diffusion and branching in imaginary time

The differential expression uses the sum of actual second coordinate derivatives,
with a variable inverse-mass coefficient and a potential-dependent growth term.
For a fixed spectrum the relative decay of an excited mode depends only on its
energy difference from the retained mode.
-/

@[expose] public section

namespace Qatlib.Concepts.ImaginaryFlow.DiffusionAnneal

open Qatlib.Concepts.ImaginaryFlow.Continuum
open Qatlib.Concepts.ImaginaryFlow.GroundLimit (imaginaryTimeState imaginaryTimeState_hasDerivAt)

noncomputable section

/-- The diffusion coefficient in the imaginary-time Schrödinger equation. -/
def diffusionCoefficient (hbar mass : ℝ) : ℝ :=
  hbar ^ 2 / (2 * mass)

/-- Increasing positive particle mass weakens the diffusion term. -/
theorem diffusionCoefficient_antitone (hbar : ℝ) {m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂) :
    diffusionCoefficient hbar m₂ ≤ diffusionCoefficient hbar m₁ := by
  exact div_le_div_of_nonneg_left (sq_nonneg hbar) (by positivity)
    (mul_le_mul_of_nonneg_left hm (by norm_num))

/-- The differential Hamiltonian with the supplied diffusion coefficient. -/
def hamiltonianAction {n : ℕ} (diffusion : ℝ) (V ψ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  -diffusion * (∑ j, secondPartial ψ j x) + V x * ψ x

/-- The diffusion and local growth-depletion terms of the imaginary-time equation. -/
def diffusionRhs {n : ℕ} (diffusion reference : ℝ) (V ψ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  diffusion * (∑ j, secondPartial ψ j x) + (reference - V x) * ψ x

/-- The local diffusion and growth expression equals the shifted negative Hamiltonian. -/
theorem diffusionRhs_eq_shifted_action {n : ℕ} (diffusion reference : ℝ)
    (V ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    diffusionRhs diffusion reference V ψ x =
      reference * ψ x - hamiltonianAction diffusion V ψ x := by
  unfold diffusionRhs hamiltonianAction
  ring

/-- A pointwise imaginary-time trajectory with supplied mass and reference-energy schedules. -/
def DiffusionEvolution {n : ℕ} (hbar : ℝ) (mass reference : ℝ → ℝ)
    (V : (Fin n → ℝ) → ℝ) (ψ : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ τ x, HasDerivAt (fun t => ψ t x)
    (diffusionRhs (diffusionCoefficient hbar (mass τ)) (reference τ) V (ψ τ) x) τ

/-- Local growth multiplies the walker intensity by this factor over an interval
where the position and reference energy are held fixed. -/
def branchFactor (reference potential τ : ℝ) : ℝ :=
  Real.exp ((reference - potential) * τ)

/-- Walkers at higher potential are attenuated over a positive time interval. -/
theorem branchFactor_lt_one {reference potential τ : ℝ} (hV : reference < potential)
    (hτ : 0 < τ) : branchFactor reference potential τ < 1 := by
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hV) hτ)

/-- Walkers at lower potential grow over a positive time interval. -/
theorem one_lt_branchFactor {reference potential τ : ℝ} (hV : potential < reference)
    (hτ : 0 < τ) : 1 < branchFactor reference potential τ := by
  exact Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hV) hτ)

/-- The scalar exponential multiplying one spectral mode in the shifted evolution. -/
def modeFactor (energy reference τ : ℝ) : ℝ :=
  Real.exp (-(energy - reference) * τ)

/-- The common reference energy cancels from the relative spectral damping. -/
theorem modeFactor_ratio (excited ground reference τ : ℝ) :
    modeFactor excited reference τ / modeFactor ground reference τ =
      Real.exp (-(excited - ground) * τ) := by
  simp only [modeFactor, ← Real.exp_sub]
  congr 1
  ring

/-- Once imaginary time reaches the inverse spectral gap, the relative mode
factor is bounded by one exponential decay factor. -/
theorem modeFactor_ratio_le_exp_neg_one {excited ground reference τ gap : ℝ}
    (hgap : 0 < gap) (hsep : gap ≤ excited - ground) (hτ : gap⁻¹ ≤ τ) :
    modeFactor excited reference τ / modeFactor ground reference τ ≤ Real.exp (-1) := by
  have ht : 0 ≤ τ := (inv_nonneg.mpr hgap.le).trans hτ
  have hm := mul_le_mul_of_nonneg_left hτ hgap.le
  rw [mul_inv_cancel₀ hgap.ne'] at hm
  have hxt := mul_le_mul_of_nonneg_right hsep ht
  rw [modeFactor_ratio, Real.exp_le_exp]
  linarith only [hm, hxt]

/-- The finite pointwise spectral expansion with an explicit initial coefficient
for each mode. -/
def spectralWave {ι X : Type*} [Fintype ι] (energy coefficient : ι → ℝ) (modes : ι → X → ℝ)
    (reference τ : ℝ) (x : X) : ℝ :=
  imaginaryTimeState (fun i => energy i - reference) coefficient (fun i => modes i x) τ

/-- Differentiating the finite expansion multiplies each mode by its shifted negative energy. -/
theorem spectralWave_hasDerivAt {ι X : Type*} [Fintype ι]
    (energy coefficient : ι → ℝ) (modes : ι → X → ℝ) (reference τ : ℝ) (x : X) :
    HasDerivAt (fun t => spectralWave energy coefficient modes reference t x)
      (-(∑ i, (energy i - reference) * (modeFactor (energy i) reference τ * coefficient i) *
        modes i x)) τ := by
  simpa only [spectralWave, modeFactor, smul_eq_mul] using
    imaginaryTimeState_hasDerivAt (fun i => energy i - reference) coefficient (fun i => modes i x) τ

end

end Qatlib.Concepts.ImaginaryFlow.DiffusionAnneal
