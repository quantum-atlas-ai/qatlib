/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Reduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# How the pointer acts on energy coherences

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We realize the proposed measurements in section V with the digital pointer of
[arXiv:quant-ph/0204013](https://arxiv.org/abs/quant-ph/0204013), equations (5) through (11).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Pointer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate Kronecker

variable {d n : ℕ} [NeZero n]

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_add_state inner_sub_state
    inner_mulVec_adjoint hamiltonianEvolution_conjTranspose hamiltonianEvolution_eigenvector
    spectral_weights_sum rankOneProjector rankOneProjector_mulVec)

/-- The one-qubit dephasing factor at energy gap Δ and half the
physical pulse duration t. -/
def attenuation (Δ t : ℝ) := (1+phase Δ t)/2

/-- Two phases combine into the phase of the energy difference. -/
theorem pair_phase (x y t : ℝ) :
    phase x t * star (phase y t) = phase (x-y) t := by
  rw [show star (phase y t) = phase y (-t) by
    simpa only [neg_neg] using phase_adjoint y (-t)]
  simp only [phase,← Complex.exp_add,Complex.ofReal_neg,Complex.ofReal_sub]
  congr 1
  ring

/-- The off-diagonal multiplier in equations (10) and (11) is
realized by the actual reduced output for arbitrary pure input. -/
theorem energy_channel (γ : ℝ) (w i j : V n d) (t : ℝ) (v : QState (V n d)) :
    Inner (state γ w i) (reduced γ w (2*t) v *ᵥ state γ w j) =
      attenuation (level γ w i - level γ w j) t *
        Inner (state γ w i) (rankOneProjector v *ᵥ state γ w j) := by
  rw [reduced_mixture,smul_mulVec,add_mulVec,rankOneProjector_mulVec,rankOneProjector_mulVec,
    inner_smul_state,inner_add_state,inner_smul_state,inner_smul_state,
    ← inner_conj_state (state γ w j) v,← inner_conj_state (state γ w j)
      (HamiltonianEvolution (H γ w) t *ᵥ v),system_component,system_component,
    star_mul,attenuation,← pair_phase]
  ring

/-- Energy populations are unchanged by the pointer, even within
a degenerate eigenspace. -/
theorem equal_energy (γ : ℝ) (w i j : V n d) (t : ℝ) (v : QState (V n d))
    (he : level γ w i = level γ w j) :
    Inner (state γ w i) (reduced γ w (2*t) v *ᵥ state γ w j) =
      Inner (state γ w i) (rankOneProjector v *ᵥ state γ w j) := by
  rw [energy_channel,he,sub_self,attenuation,phase_zero]
  ring

/-- The coherence of a pair of distinct energies vanishes exactly
at the half-turn time for their energy difference. -/
theorem split_energy (γ : ℝ) (w i j : V n d) (t : ℝ) (v : QState (V n d))
    (ht : t*(level γ w i-level γ w j) = Real.pi) :
    Inner (state γ w i) (reduced γ w (2*t) v *ᵥ state γ w j) = 0 := by
  have he : phase (level γ w i-level γ w j) t = -1 := by
    rw [phase,mul_assoc,← Complex.ofReal_mul,ht,neg_mul,mul_comm Complex.I,
      Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  rw [energy_channel,attenuation,he]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
