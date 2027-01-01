/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.WalkDerivative
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Conservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The instantaneous energy along a time-dependent walk

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_sub_state
    inner_mulVec_adjoint spectral_weights_sum)

/-- Expectation of the kinetic operator in a test state. -/
def kinetic (v : QState (V n d)) :=
  ∑ m : V n d, energy m * ‖Inner (mode m) v‖^2

/-- Positivity of the kinetic expectation. -/
theorem kinetic_nonneg (v : QState (V n d)) : 0 ≤ kinetic v :=
  sum_nonneg fun m _ => mul_nonneg (energy_nonneg m) (sq_nonneg _)

/-- Full energy at hopping rate b, evaluated on a possibly different
instant of the evolving state. -/
def expectation (w : V n d) (b : ℝ) (v : QState (V n d)) :=
  b*kinetic v - ‖v w‖^2

/-- The real expression agrees with the Hermitian quadratic form. -/
theorem expectation_eq (w : V n d) (b : ℝ) (v : QState (V n d)) :
    (expectation w b v:ℂ) = Inner v (H b w *ᵥ v) := by
  rw [total_energy,kinetic_form,expectation,kinetic,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_sum]

/-- A smaller hopping rate cannot raise the energy of a fixed state. -/
theorem expectation_mono (w : V n d) (v : QState (V n d)) :
    Monotone (fun b => expectation w b v) := by
  intro x y h
  exact sub_le_sub (mul_le_mul_of_nonneg_right h (kinetic_nonneg v)) (le_refl _)

/-- The energy at a fixed instantaneous Hamiltonian has derivative
zero at the corresponding instant of the true evolution. -/
theorem frozen_deriv (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ) (t : ℝ) :
    HasDerivAt (fun x => expectation w (γ t) (searchState w γ x)) 0 t := by
  have hv := searchState_deriv w h t
  have hx := pairing_deriv hv (fixed_action_deriv (H (γ t) w) hv)
  rw [inner_smul_left_state,Complex.star_def,map_neg,Complex.conj_I,neg_neg,
    mulVec_smul,inner_smul_state,inner_mulVec_adjoint (H (γ t) w) (searchState w γ t),
    (H_hermitian (γ t) w).eq] at hx
  have h0 : HasDerivAt (fun x => ((expectation w (γ t) (searchState w γ x)):ℂ)) 0 t := by
    simp_rw [expectation_eq]
    convert hx using 1
    ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h0

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
