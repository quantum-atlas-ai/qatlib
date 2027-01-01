/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PrintedCurve
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two rank-one potentials before making an orthogonal approximation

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

/-- Negative oracle Hamiltonian retaining just one free projector at
level a. The two defining vectors can have a nonzero overlap. -/
def rankModel (s w : EuclideanSpace ℂ V) (a : ℝ) := -plusOracle (target s) a w

/-- Mean energy of the two-level part. -/
def rankMean (a : ℝ) := -(1+a)/2

/-- Half-gap with the exact overlap ε. -/
def rankFrequency (a ε : ℝ) := Real.sqrt ((1-a)^2/4 + a*ε^2)

/-- The denominator is positive at nonzero overlap for positive a. -/
theorem rank_pos (ha : 0 < a) (he : 0 < ε) : 0 < rankFrequency a ε := by
  unfold rankFrequency
  positivity

/-- Gap identity without discarding the factor a multiplying ε². -/
theorem rank_sq (ha : 0 ≤ a) (ε : ℝ) :
    rankFrequency a ε ^ 2 = (1-a)^2/4 + a*ε^2 :=
  Real.sq_sqrt (by positivity)

/-- The centered action on the input. -/
theorem rank_input (hs : ‖s‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ)) (a : ℝ) :
    op (shifted (rankModel s w a) (rankMean a)) s =
      (((1-a)/2:ℝ):ℂ) • s - (ε:ℂ) • w := by
  rw [shifted_eval,rankModel,map_neg,_root_.neg_apply,apply_plus,apply_target,
    unit_inner hs,one_smul,he,rankMean]
  push_cast
  module

/-- The centered action on the marked ray. -/
theorem rank_target (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ)) (a : ℝ) :
    op (shifted (rankModel s w a) (rankMean a)) w =
      -((a*ε:ℝ):ℂ) • s - (((1-a)/2:ℝ):ℂ) • w := by
  have hf : ⟪s,w⟫_ℂ = (ε:ℂ) := by rw [← inner_conj_symm,he,Complex.conj_ofReal]
  rw [shifted_eval,rankModel,map_neg,_root_.neg_apply,apply_plus,apply_target,
    unit_inner hw,one_smul,hf,rankMean]
  push_cast
  module

/-- The first column after squaring the centered generator. -/
theorem rank_square (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ)) (ha : 0 ≤ a) :
    let H := shifted (rankModel s w a) (rankMean a)
    op H (op H s) = (rankFrequency a ε:ℂ)^2 • s := by
  dsimp only
  rw [rank_input hs he,map_sub,map_smul,map_smul,rank_input hs he,rank_target hw he,
    ← Complex.ofReal_pow,rank_sq ha]
  push_cast
  module

/-- The centered matrix element that multiplies the sine. -/
theorem rank_cross (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ)) (a : ℝ) :
    ⟪w,op (shifted (rankModel s w a) (rankMean a)) s⟫_ℂ = -(((1+a)*ε/2:ℝ):ℂ) := by
  rw [rank_input hs he,inner_sub_right,inner_smul_right,inner_smul_right,
    unit_inner hw,he]
  push_cast
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
