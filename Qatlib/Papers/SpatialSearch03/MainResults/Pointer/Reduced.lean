/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Branches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact partial trace of the physical pointer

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
open Qatlib.Foundations.PureStateMath.PolymorphicPartialTrace

/-- The two pointer preparations carry equal weights. -/
theorem pointer_weight (z : Bool) : ‖Uniform Bool z‖^2 = (1:ℝ)/2 := by
  rw [Uniform,Fintype.card_bool,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,
    Real.sq_sqrt (by positivity)]
  norm_num

/-- The density matrix of the vertex register after discarding the
ancillary qubit, keeping every outcome. -/
def reduced (γ : ℝ) (w : V n d) (τ : ℝ) (v : QState (V n d)) :=
  partialTraceRight (rankOneProjector (coupled γ w τ v))

/-- The outer product in one momentum branch, including its prior
weight. -/
theorem column_outer (γ : ℝ) (w : V n d) (τ : ℝ) (v : QState (V n d))
    (z : Bool) (x y : V n d) :
    rankOneProjector (coupled γ w τ v) (x,z) (y,z) =
      (1/2:ℂ) * rankOneProjector
        (HamiltonianEvolution (H γ w) (τ*momentum z) *ᵥ v) x y := by
  change column (coupled γ w τ v) z x * conj (column (coupled γ w τ v) z y) = _
  rw [coupled_column]
  have hh : Uniform Bool z * conj (Uniform Bool z) = (1/2:ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,pointer_weight]
    norm_num
  simp only [rankOneProjector,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,map_mul]
  rw [← hh]
  ring

/-- Exact channel on pure inputs. A pulse of duration 2t gives an
equal mixture of the input and the result of the ordinary walk of
duration t, with no spectral approximation. -/
theorem reduced_mixture (γ : ℝ) (w : V n d) (t : ℝ) (v : QState (V n d)) :
    reduced γ w (2*t) v =
      (1/2:ℂ) • (rankOneProjector v +
        rankOneProjector (HamiltonianEvolution (H γ w) t *ᵥ v)) := by
  ext x y
  rw [reduced,partialTraceRight_apply,Fintype.sum_bool,column_outer,column_outer,
    show 2*t*momentum true = t by simp [momentum];ring,
    show 2*t*momentum false = 0 by simp [momentum],
    hamiltonianEvolution_zero,one_mulVec,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

/-- The diagonal of the true partial trace equals the position
marginal of the joint Born distribution. -/
theorem reduced_born (γ : ℝ) (w : V n d) (τ : ℝ) (v : QState (V n d)) (x : V n d) :
    reduced γ w τ v x x =
      ((∑ z : Bool, BornProb (coupled γ w τ v) (x,z):ℝ):ℂ) := by
  rw [reduced,partialTraceRight_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [rankOneProjector,Matrix.of_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,BornProb]

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
