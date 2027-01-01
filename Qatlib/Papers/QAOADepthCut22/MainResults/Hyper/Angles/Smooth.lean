/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Binary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Smoothness of the numerical objective in all 2p parameters

The differentiation below uses the infinite-degree recurrence itself.
No inference about gradients is made by differentiating a pointwise
limit in the degree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Message
open scoped ContDiff

namespace Search

/-- The phase block and the mixer block, in the order of the printed data. -/
abbrev Coord (p : ℕ) := Fin p ⊕ Fin p

/-- An unrestricted real angle vector at depth p. -/
abbrev Point (p : ℕ) := Coord p → ℝ

variable {p : ℕ}

/-- Restrict a point to its p phase angles. -/
def phase (x : Point p) (i : Fin p) := x (.inl i)

/-- Restrict a point to its p mixer angles. -/
def mixer (x : Point p) (i : Fin p) := x (.inr i)

/-- The real part of the limiting coefficient at this point. -/
def value (k : ℕ) (x : Point p) := (infiniteValue k (mixer x) (phase x)).re

/-- The graph specialization is exactly Eq. (3.11). -/
theorem binary (x : Point p) : value 1 x = (nuPInf (mixer x) (phase x)).re :=
  congrArg Complex.re (binary_infinite _ _)

private theorem angle_smooth (i : Fin (2*p)) :
    ContDiff ℝ ∞ fun x : Point p => edgeAngle (mixer x) i := by
  unfold edgeAngle mixer
  by_cases h : i.val < p
  · simp only [dite_eq_left h]
    exact contDiff_apply ℝ _ _
  · simp only [dite_eq_right h]
    exact (contDiff_apply ℝ _ _).neg

private theorem phase_smooth (j : Pos p) :
    ContDiff ℝ ∞ fun x : Point p => (Gamma (phase x) j : ℂ) := by
  refine Complex.ofRealCLM.contDiff.comp (f := fun x : Point p => Gamma (phase x) j) ?_
  unfold Gamma phase
  by_cases h : j.val < p
  · simp only [dite_eq_left h]
    exact contDiff_apply ℝ _ _
  · simp only [dite_eq_right h]
    by_cases h' : j.val = p
    · simp only [dite_eq_left h']
      exact contDiff_const
    · simp only [dite_eq_right h']
      exact (contDiff_apply ℝ _ _).neg

private theorem path_smooth (a : Bits p) :
    ContDiff ℝ ∞ fun x : Point p => f (mixer x) a := by
  unfold f
  refine contDiff_const.mul (contDiff_prod fun i _ => ?_)
  unfold q
  by_cases h : a i.castSucc = a i.succ
  · simp only [ite_eq_left h]
    exact Complex.ofRealCLM.contDiff.comp (angle_smooth i).cos
  · simp only [ite_eq_right h]
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (angle_smooth i).sin)

/-- Every step of the matrix recurrence is smooth in all angle coordinates. -/
theorem correlation_smooth (k m : ℕ) (j l : Pos p) :
    ContDiff ℝ ∞ fun x : Point p => correlation k (mixer x) (phase x) m j l := by
  induction m generalizing j l with
  | zero =>
    simp only [correlation,moment]
    exact ContDiff.sum fun a _ => ((path_smooth a).mul contDiff_const).mul contDiff_const
  | succ m ih =>
    simp only [correlation,moment,exponent]
    refine ContDiff.sum fun a _ =>
      ((path_smooth a).mul (ContDiff.cexp (contDiff_const.mul ?_))).mul contDiff_const
    exact ContDiff.sum fun r _ => ContDiff.sum fun s _ =>
      ((((ih r s).pow k).mul (phase_smooth r)).mul (phase_smooth s)).mul contDiff_const

/-- The objective is smooth for every depth and arity. -/
theorem smooth (k p : ℕ) : ContDiff ℝ ∞ (value (p := p) k) := by
  unfold value infiniteValue
  refine Complex.reCLM.contDiff.comp (contDiff_const.mul ?_)
  exact ContDiff.sum fun j _ =>
    (phase_smooth j).mul ((correlation_smooth k p (middle p) j).pow _)

end Search

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
