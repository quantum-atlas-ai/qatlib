/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Reduced
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The final site measurement after one energy measurement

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

/-- Every position ket is an eigenstate of the final oracle. Measuring
position refines the final energy measurement and gives the actual site. -/
theorem final_oracle (w x : V n d) :
    H 0 w *ᵥ Ket x = ((if x = w then -1 else 0 : ℝ):ℂ) • Ket x := by
  rw [H_apply,Complex.ofReal_zero,zero_smul,zero_sub]
  by_cases h : x = w
  · subst x
    simp
  · simp [Qatlib.Foundations.PureStateMath.Ket,h,Ne.symm h]

/-- Unconditional output distribution of the digital measurement
followed by position readout. The pointer is discarded. -/
def outcome (γ : ℝ) (w : V n d) (τ : ℝ) (x : V n d) : ℝ :=
  ∑ z : Bool, BornProb (coupled γ w τ (Uniform (V n d))) (x,z)

/-- The marginal is a probability distribution at every pulse time. -/
theorem outcome_normalized (γ : ℝ) (w : V n d) (τ : ℝ) :
    (∀ x, 0 ≤ outcome γ w τ x) ∧ ∑ x, outcome γ w τ x = 1 := by
  have hu := coupled_normalized γ w τ (normalized_uniform
    (I:=V n d) (by rw [volume];exact pow_pos (NeZero.pos n) _))
  unfold Normalized at hu
  rw [Fintype.sum_prod_type] at hu
  exact ⟨fun _ => sum_nonneg fun _ _ => sq_nonneg _,hu⟩

/-- Equal weights of the idle and active branches determine the
entire output distribution on the lattice. -/
theorem outcome_mixture (γ : ℝ) (w : V n d) (t : ℝ) (x : V n d) :
    outcome γ w (2*t) x =
      (‖Uniform (V n d) x‖^2 + ‖evolved γ w t x‖^2)/2 := by
  apply Complex.ofReal_injective
  rw [outcome,← reduced_born,reduced_mixture,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  simp only [evolved,rankOneProjector,Matrix.of_apply,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat]
  ring

/-- In particular the success probability is exactly the arithmetic
mean of the fixed walk success and the reciprocal volume. -/
theorem pointer_success (γ : ℝ) (w : V n d) (t : ℝ) :
    outcome γ w (2*t) w = (((n:ℝ)^d)⁻¹ + success γ w t)/2 := by
  rw [outcome_mixture,mark_evolved,success,Uniform,volume,Nat.cast_pow,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,Real.sq_sqrt (volume_pos n d).le]

/-- The dynamic measurement retains at least half the success
probability of the corresponding ordinary walk. -/
theorem pointer_retains (γ : ℝ) (w : V n d) (t : ℝ) :
    success γ w t / 2 ≤ outcome γ w (2*t) w := by
  rw [pointer_success]
  linarith [inv_pos.mpr (volume_pos n d)]

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
