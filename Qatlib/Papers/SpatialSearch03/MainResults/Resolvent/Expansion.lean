/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact amplitude expansion without a two-state approximation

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
    inner_mulVec_adjoint hamiltonianEvolution_eigenvector spectral_weights_sum)

variable (γ : ℝ) (w : V n d)

/-- Real-time Schrödinger phase of an energy eigenstate. -/
def phase (E t : ℝ) := Complex.exp ((-Complex.I * (t : ℂ)) * (E : ℂ))

theorem phase_norm (E t : ℝ) : ‖phase E t‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem phase_add (a b t : ℝ) : phase (a+b) t = phase a t * phase b t := by
  simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]

theorem phase_start (E : ℝ) : phase E 0 = 1 := by simp [phase]

theorem evolution_basis (t : ℝ) (x i : V n d) :
    (HamiltonianEvolution (H γ w) t * basis γ w) x i =
      phase (level γ w i) t * state γ w i x :=
  congrFun (hamiltonianEvolution_eigenvector _ _ _ t (basis_eigen γ w i)) x

/-- Real signed spectral coefficient. Its sign reverses exactly with energy. -/
def weight (i : V n d) := -Real.sqrt ((n : ℝ)^d) * level γ w i * mass γ w i

theorem signal_sum (t : ℝ) :
    signal γ w t = ∑ i, phase (level γ w i) t * (weight γ w i : ℂ) := by
  rw [signal,marked_inner,← reconstruct γ w (Uniform (V n d)),mulVec_mulVec]
  conv_lhs => unfold Matrix.mulVec dotProduct
  refine sum_congr rfl fun i _ => ?_
  change (HamiltonianEvolution (H γ w) t * basis γ w) w i *
    Inner (state γ w i) (Uniform (V n d)) = _
  rw [evolution_basis,mul_assoc]
  rw [coefficient]
  rfl

theorem weight_sum :
    ∑ i, weight γ w i = (Real.sqrt ((n : ℝ)^d))⁻¹ := by
  have h := signal_sum γ w 0
  simp only [signal_at_zero,phase_start,one_mul,← Complex.ofReal_sum,← Complex.ofReal_inv] at h
  exact Complex.ofReal_injective h.symm

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
