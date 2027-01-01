/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A test for mixed output from the one-qubit pointer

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

/-- A rank-one outer product has zero two-coordinate principal minors. -/
theorem pure_minor {ι : Type} (v : QState ι) (x y : ι) :
    rankOneProjector v x x * rankOneProjector v y y -
      rankOneProjector v x y * rankOneProjector v y x = 0 := by
  simp only [rankOneProjector,Matrix.of_apply]
  ring

/-- A two-state mixture has a principal minor determined by the
antisymmetric product of the input amplitudes. -/
theorem mixture_minor {ι : Type} (u v : QState ι) (x y : ι) :
    let ρ := (1/2:ℂ) • (rankOneProjector u + rankOneProjector v)
    4*(ρ x x*ρ y y - ρ x y*ρ y x) =
      ((‖u x*v y-u y*v x‖^2:ℝ):ℂ) := by
  dsimp only
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  simp only [rankOneProjector,Matrix.of_apply,Matrix.smul_apply,Matrix.add_apply,
    smul_eq_mul,map_sub,map_mul]
  ring

/-- If the equal mixture were a pure outer product, every pair of
coordinates would be proportional. -/
theorem pure_mixture {ι : Type} (u v z : QState ι)
    (h : (1/2:ℂ) • (rankOneProjector u + rankOneProjector v) = rankOneProjector z)
    (x y : ι) : u x*v y = u y*v x := by
  have he := mixture_minor u v x y
  dsimp only at he
  rw [h,pure_minor,mul_zero,← Complex.ofReal_zero,Complex.ofReal_inj] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm))

/-- A pure reduced output on the uniform input would require the
walk to have remained constant in position space. -/
theorem pure_forces_constant (γ : ℝ) (w : V n d) (t : ℝ) {v : QState (V n d)}
    (h : reduced γ w (2*t) (Uniform (V n d)) = rankOneProjector v)
    (x : V n d) : evolved γ w t x = evolved γ w t w := by
  rw [reduced_mixture] at h
  have he := pure_mixture _ _ _ h w x
  have hp : (Real.sqrt ((n:ℝ)^d):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scale_pos n d).ne'
  simp only [Uniform,volume,Nat.cast_pow] at he
  exact mul_left_cancel₀ (inv_ne_zero hp) he

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
