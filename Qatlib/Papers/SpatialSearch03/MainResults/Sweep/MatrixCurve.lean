/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Evolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Differentiation of a moving state under a variable propagator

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

/-- A matrix derivative controls every entry in the operator norm topology. -/
theorem entry_deriv {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {t : ℝ} (h : HasDerivAt M M' t)
    (i j : ι) : HasDerivAt (fun x => M x i j) (M' i j) t := by
  let f := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact f.hasFDerivAt.comp_hasDerivAt t h

/-- Product rule for the original column-vector representation. -/
theorem action_deriv {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {t : ℝ} (h : HasDerivAt M M' t)
    {v : ℝ → QState ι} {v' : QState ι} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun x => M x *ᵥ v x) (M' *ᵥ v t + M t *ᵥ v') t := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [mulVec,dotProduct,Pi.add_apply,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (entry_deriv h i j).mul (hasDerivAt_pi.mp hv j)

/-- Change the representation of the derivative to use the Hilbert norm. -/
theorem euclidean_deriv {ι : Type} [Fintype ι]
    {v : ℝ → QState ι} {v' : QState ι} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun x => toEuclidean_fromVec (v x)) (toEuclidean_fromVec v') t := by
  let f := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).symm
  exact f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hv

/-- Residual of a test curve propagated to the same endpoint at every time. -/
theorem residual_deriv (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate) (s t : ℝ)
    {v : ℝ → QState (V n d)} {v' : QState (V n d)} (hv : HasDerivAt v v' s) :
    HasDerivAt (fun u => toEuclidean_fromVec (walk w rate u t *ᵥ v u))
      (toEuclidean_fromVec (walk w rate s t *ᵥ
        (Complex.I • (H (rate s) w *ᵥ v s) + v'))) s := by
  have he := action_deriv (walk_start_deriv w h s t) hv
  rw [← mulVec_mulVec,smul_mulVec,← mulVec_add] at he
  exact euclidean_deriv he

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
