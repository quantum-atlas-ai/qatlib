/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.StateBounds
public import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The ordered propagator for a variable hopping rate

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

/-- The actual time-dependent propagator from s to t with the original
unit-strength marking term and the specified hopping schedule. -/
def walk (w : V n d) (rate : ℝ → ℝ) (s t : ℝ) :=
  orderedEvolution (fun u => Complex.I • H (rate u) w) s t

omit [NeZero n] in
/-- A continuous hopping schedule gives a continuous matrix generator. -/
theorem matrix_continuous (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate) :
    Continuous (fun u => H (rate u) w) := by
  unfold H
  exact ((Complex.continuous_ofReal.comp h).smul continuous_const).sub continuous_const

/-- The time-ordered propagator is unitary between every pair of times. -/
theorem walk_unitary (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate) (s t : ℝ) :
    walk w rate s t ∈ Matrix.unitaryGroup (V n d) ℂ :=
  ordered_evolution_hermitian_unitary (V n d) (fun u => H (rate u) w)
    (matrix_continuous w h) (fun _ => H_hermitian _ _) s t

/-- A zero-duration segment acts as the identity. -/
theorem walk_self (w : V n d) (rate : ℝ → ℝ) (t : ℝ) : walk w rate t t = 1 :=
  orderedEvolution_self _ _

/-- Composing evolution across any intermediate time reproduces the
single propagator with the same schedule. -/
theorem walk_comp (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate) (s r t : ℝ) :
    walk w rate r t * walk w rate s r = walk w rate s t :=
  orderedEvolution_cocycle (fun u => Complex.I • H (rate u) w)
    ((continuous_const (y := Complex.I)).smul (matrix_continuous w h)) s r t

/-- Unitary time-ordered evolution preserves the physical Euclidean norm. -/
theorem walk_norm (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate)
    (s t : ℝ) (v : QState (V n d)) :
    ‖toEuclidean_fromVec (walk w rate s t *ᵥ v)‖ = ‖toEuclidean_fromVec v‖ := by
  have he := norm_toEuclideanCLM_of_mem_unitaryGroup (walk_unitary w h s t)
    (toEuclidean_fromVec v)
  rw [toEuclideanCLM_applyGate] at he
  exact he

/-- Starting-time derivative, used to propagate a moving trial state to a
fixed terminal time. -/
theorem walk_start_deriv (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate) (s t : ℝ) :
    HasDerivAt (fun u => walk w rate u t)
      (walk w rate s t * (Complex.I • H (rate s) w)) s :=
  orderedEvolution_hasDerivAt_start (fun u => Complex.I • H (rate u) w)
    ((continuous_const (y := Complex.I)).smul (matrix_continuous w h)) t s

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
