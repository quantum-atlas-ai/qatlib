/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TwoRays
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite curve and detuning loss for two nonorthogonal rays

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Exact probability for the rank-one truncation of equation 51. -/
def rankHit (s w : EuclideanSpace ℂ V) (a t : ℝ) :=
  ‖⟪w,walk (rankModel s w a) t s⟫_ℂ‖^2

/-- Both quadratures for the actual initial state. -/
theorem rank_curve (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ))
    (ha : 0 < a) (hp : 0 < ε) (t : ℝ) :
    let r := rankFrequency a ε
    rankHit s w a t = ε^2 * Real.cos (r*t)^2 +
      ((1+a)*ε/2/r)^2 * Real.sin (r*t)^2 :=
  square_read (rank_pos ha hp) (rank_square hs hw he ha.le) he (rank_cross hs hw he a) t

/-- Exact loss, decomposed into detuning and clock contributions. -/
theorem rank_deficit (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ))
    (ha : 0 < a) (hp : 0 < ε) (t : ℝ) :
    let r := rankFrequency a ε
    r^2 * (1-rankHit s w a t) =
      (1-ε^2) * ((1-a)^2/4 + a*ε^2*Real.cos (r*t)^2) := by
  have hr := rank_pos ha hp
  dsimp only
  rw [rank_curve hs hw he ha hp]
  have hu := Real.sin_sq_add_cos_sq (rankFrequency a ε*t)
  rw [show Real.sin (rankFrequency a ε*t)^2 =
    1-Real.cos (rankFrequency a ε*t)^2 by linarith]
  have hv (x y : ℝ) (hy : 0 < y) :
      y^2 * (1 - (ε^2*x + ((1+a)*ε/2/y)^2*(1-x))) =
      y^2*(1-ε^2*x)-((1+a)*ε/2)^2*(1-x) := by
    field_simp
    ring
  rw [hv _ _ hr,rank_sq ha.le]
  ring

/-- A lower bound on the loss independent of the waiting time. -/
theorem rank_loss (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ))
    (ha : 0 < a) (hp : 0 < ε) (hu : ε ≤ 1) (t : ℝ) :
    (1-ε^2) * ((1-a)^2/4) ≤ rankFrequency a ε ^ 2 * (1-rankHit s w a t) := by
  rw [rank_deficit hs hw he ha hp]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by nlinarith)

/-- The exact resonance curve has a finite additive overlap term. -/
theorem rank_resonance (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ))
    (hp : 0 < ε) (t : ℝ) :
    rankHit s w 1 t = ε^2+(1-ε^2)*Real.sin (ε*t)^2 := by
  have he' : rankFrequency 1 ε = ε := by
    simp [rankFrequency,Real.sqrt_sq hp.le]
  rw [rank_curve hs hw he zero_lt_one hp,he',show (1+1)*ε/2/ε=1 by field_simp; norm_num]
  linarith [congrArg (fun q => ε^2*q) (Real.sin_sq_add_cos_sq (ε*t))]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
