/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.SearchState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact evolution equation for a general continuous schedule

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
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution

/-- The derivative in the terminal time satisfies the Schrödinger
equation, including when the rate itself has no derivative. -/
theorem walk_end_deriv (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ) (a t : ℝ) :
    HasDerivAt (walk w γ a) (-((Complex.I • H (γ t) w) * walk w γ a t)) t :=
  orderedEvolution_hasDerivAt (fun u => Complex.I • H (γ u) w)
    ((continuous_const (y:=Complex.I)).smul (matrix_continuous w h)) a t

/-- Differential equation for the physical register. -/
theorem searchState_deriv (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ) (t : ℝ) :
    HasDerivAt (searchState w γ)
      ((-Complex.I) • (H (γ t) w *ᵥ searchState w γ t)) t := by
  have hx := action_deriv (walk_end_deriv w h 0 t) (hasDerivAt_const t (Uniform (V n d)))
  rw [mulVec_zero,add_zero,neg_mulVec,← mulVec_mulVec,smul_mulVec,← neg_smul] at hx
  exact hx

/-- Continuity of the true time-dependent state. -/
theorem searchState_continuous (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ) :
    Continuous (searchState w γ) :=
  continuous_iff_continuousAt.mpr fun t => (searchState_deriv w h t).continuousAt

/-- A fixed matrix acting on a differentiable vector. -/
theorem fixed_action_deriv {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {v : ℝ → QState ι} {v' : QState ι} {t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun u => A *ᵥ v u) (A *ᵥ v') t := by
  have hx := action_deriv (hasDerivAt_const t A) hv
  rw [zero_mulVec,zero_add] at hx
  exact hx

/-- Product rule for the library inner product, with the scalar
parameter real. -/
theorem pairing_deriv {ι : Type} [Fintype ι] {u v : ℝ → QState ι}
    {u' v' : QState ι} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun x => Inner (u x) (v x)) (Inner u' (v t) + Inner (u t) v') t := by
  simp only [Qatlib.Foundations.PureStateMath.Inner,dotProduct,Pi.star_apply,
    ← sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_pi.mp hu i).star.mul (hasDerivAt_pi.mp hv i)

/-- A single fixed matrix element as a function of time. -/
theorem component_deriv {ι : Type} [Fintype ι] (u : QState ι)
    {v : ℝ → QState ι} {v' : QState ι} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun x => Inner u (v x)) (Inner u v') t := by
  have he := pairing_deriv (hasDerivAt_const t u) hv
  rw [show Inner (0 : QState ι) (v t) = 0 by
    simp [Qatlib.Foundations.PureStateMath.Inner,dotProduct],zero_add] at he
  exact he

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
