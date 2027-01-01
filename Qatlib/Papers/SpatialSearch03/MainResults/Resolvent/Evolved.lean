/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.OffCritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact spectral data along the marked evolution

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_sub_state
    inner_mulVec_adjoint hamiltonianEvolution_conjTranspose hamiltonianEvolution_eigenvector spectral_weights_sum)

variable (γ : ℝ) (w : V n d)

/-- State before the final measurement, with the same uniform preparation as in signal. -/
def evolved (t : ℝ) : QState (V n d) :=
  HamiltonianEvolution (H γ w) t *ᵥ Uniform (V n d)

theorem mark_evolved (t : ℝ) : evolved γ w t w = signal γ w t := by
  rw [signal,marked_inner,evolved]

theorem evolved_normalized (t : ℝ) : Normalized (evolved γ w t) :=
  normalized_applyGate (hamiltonianEvolution_unitary (H_hermitian γ w) t)
    (normalized_uniform (by rw [volume];exact pow_pos (NeZero.pos n) _))

theorem phase_adjoint (E t : ℝ) : star (phase E (-t)) = phase E t := by
  simp [phase,← Complex.exp_conj]

theorem state_evolved (t : ℝ) (i : V n d) :
    Inner (state γ w i) (evolved γ w t) =
      phase (level γ w i) t * Inner (state γ w i) (Uniform (V n d)) := by
  rw [evolved,inner_mulVec_adjoint,hamiltonianEvolution_conjTranspose _ (H_hermitian γ w),
    hamiltonianEvolution_eigenvector _ _ _ _ (basis_eigen γ w i),inner_smul_left_state]
  rw [← phase,phase_adjoint]

theorem evolved_mass (t : ℝ) (i : V n d) :
    ‖Inner (state γ w i) (evolved γ w t)‖^2 = mass γ w i := by
  rw [state_evolved,norm_mul,phase_norm,one_mul,mass]

theorem parseval_pair {U : Matrix (V n d) (V n d) ℂ} (h : U ∈ unitaryGroup (V n d) ℂ)
    (x y : QState (V n d)) :
    Inner x y = ∑ i, conj (Inner (fun j => U j i) x) * Inner (fun j => U j i) y := by
  have h1 : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp h
  have he := inner_mulVec_adjoint U x (Uᴴ *ᵥ y)
  rw [mulVec_mulVec,h1,one_mulVec] at he
  exact he

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
