/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedMode
public import Qatlib.Papers.Connectivity14.MainResults.SimplexComplete
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two exact checks on the supplement and the numerical captions

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- The full joined combinatorial Laplacian cannot be positive definite.
Its null vector is the physical nonzero uniform input. -/
theorem joined_singular (j : Fin m) : ¬ (Joined.laplacian j).PosDef := by
  intro hp
  have h : Joined.laplacian j *ᵥ (Joined.start m).ofLp = 0 := by
    funext v
    rw [← at_vertex,Joined.laplace_uniform,PiLp.zero_apply]
    rfl
  have he : (Joined.start m).ofLp = 0 :=
    hp.mulVec_injective (h.trans (Matrix.mulVec_zero _).symm)
  have hz : Joined.start m = 0 := by
    apply WithLp.ofLp_injective
    exact he
  have hu := Joined.start_norm (Nat.zero_lt_of_lt j.isLt)
  rw [hz,norm_zero] at hu
  exact zero_ne_one hu

/-- At M=100, the paper's two exact durations round to 785.40 and
15.71 respectively. This checks the inconsistent second-stage figure
captions independently of the evolution estimates. -/
theorem captions :
    785.398 < simplexTime1 100 ∧ simplexTime1 100 < 785.399 ∧
    15.707 < simplexTime2 100 ∧ simplexTime2 100 < 15.709 ∧
    0.04 < 15.75-simplexTime2 100 := by
  have hs : Real.sqrt 100 = 10 := by
    rw [show (100:ℝ) = 10^2 by norm_num,Real.sqrt_sq (by norm_num)]
  unfold simplexTime1 simplexTime2
  rw [hs]
  exact ⟨by linarith [Real.pi_gt_d6],by linarith [Real.pi_lt_d6],
    by linarith [Real.pi_gt_d6],by linarith [Real.pi_lt_d6],by linarith [Real.pi_lt_d6]⟩

end Qatlib.Papers.Connectivity14.MainResults.Physical
