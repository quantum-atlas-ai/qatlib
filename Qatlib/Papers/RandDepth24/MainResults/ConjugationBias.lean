/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RandDepth24.MainResults.ChannelGenerator
public import Qatlib.Papers.RandDepth24.MainResults.GeometricError

@[expose] public section

/-!
# Extrapolation of the actual averaged conjugations

The qDRIFT sample in [RandDepth24] applies conjugation by the
exponential of a sampled generator. The exponential of the
Liouville commutator gives this exact channel. Consequently the
geometric bias theorem applies to the averaged conjugations and
the ideal full Hamiltonian conjugation.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.CommutLCHS26.MainResults.ChebyshevNodes
open Set
open scoped BigOperators

namespace Qatlib.Papers.RandDepth24.MainResults

variable {A J : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Fintype J]

/-- Conjugate a state by the exponential of one generator. For a
skew-adjoint generator the right multiplier is the adjoint gate. -/
noncomputable def generatedConjugation (h : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mulLeftRight ℂ A (NormedSpace.exp h) (NormedSpace.exp (-h))

/-- The one-step ensemble of independent selected term conjugations. -/
noncomputable def qdriftConjugationStep (p : J → ℝ) (H : J → A) (z : ℂ) : A →L[ℂ] A :=
  ∑ j, (p j : ℂ) • generatedConjugation (z • H j)

variable [CompleteSpace A]

/-- The algebraic mean step is exactly the one-step ensemble of
term conjugations on the underlying state space. -/
theorem qdrift_mean_step_conjugation (p : J → ℝ) (H : J → A) (z : ℂ) :
    meanChannelStep (fun j => (p j : ℂ)) (fun j => channelGenerator (H j)) z =
      qdriftConjugationStep p H z := by
  unfold meanChannelStep qdriftConjugationStep
  apply Finset.sum_congr rfl
  intro j _
  rw [channel_generator_smul]
  congr 1
  ext ρ
  exact channel_generator_exp (z • H j) ρ

/-- Exponentiating the averaged Liouville generator gives ideal evolution
under the averaged Hamiltonian on the same state space. -/
theorem qdrift_ideal_conjugation (p : J → ℝ) (H : J → A) :
    NormedSpace.exp (∑ j, (p j : ℂ) • channelGenerator (H j)) =
      generatedConjugation (∑ j, (p j : ℂ) • H j) := by
  rw [← channel_generator_sum]
  ext ρ
  exact channel_generator_exp _ _

/-- The measured integer-depth design admits a geometric bound for
the bias of the actual weighted qDRIFT conjugation maps. -/
theorem qdrift_conjugation_bias [Nontrivial A] (p : J → ℝ) (H : J → A) (hp : ∑ j, p j = 1) :
    ∃ scale : ℕ, 0 < scale ∧ ∃ q ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ m : ℕ, 0 < m →
      ‖(∑ i : Fin m, (weight m i : ℂ) •
          (qdriftConjugationStep p H ((conditionedDepth scale m i : ℂ)⁻¹)) ^ conditionedDepth scale m i)
        - generatedConjugation (∑ j, (p j : ℂ) • H j)‖ ≤
      C * q^m * ((2 + 2 / Real.log 2) * Real.log ((m : ℝ) + 1)) := by
  have hpc : (∑ j, (p j : ℂ)) = 1 := by exact_mod_cast hp
  simpa only [qdrift_mean_step_conjugation, qdrift_ideal_conjugation] using
    conditioned_mean_channel_error (fun j => (p j : ℂ)) (fun j => channelGenerator (H j)) hpc

end Qatlib.Papers.RandDepth24.MainResults
