/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.TrialWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite remainder after the binomial tangent test
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- Quadratic Taylor coefficient of the three-body cost. -/
def curvature (p : ℝ) := -20+28*p

/-- Coefficient of the first reciprocal-size correction. -/
def d1 (u : ℝ) := 16*u-12*u^2

/-- Coefficient of the second reciprocal-size correction. -/
def d2 (u : ℝ) := 8*u/3

/-- Finite cubic cost in grid coordinates. -/
def cubic (u h : ℝ) := gSym 3 u-h*d1 u+h^2*d2 u

/-- The correction factor shared by the coherent trial energy and the field. -/
def fraction (h : ℝ) := (1-h)*(1-2*h)

/-- Rewriting the physical finite diagonal for q=3. -/
theorem cubic_eq (hn : 0 < n) (i : ℕ) :
    cost 3 n i = cubic (position n i) (1/n) := by
  unfold cost scale cost13 cubic gSym d1 d2 position
  norm_num only [Nat.cast_ofNat]
  field_simp
  ring

/-- Constant term in the normalized difference from the tangent. -/
def A0 (p h : ℝ) := -curvature p*(p*(1-p))+h*(d2 p-2*gSym 3 p)

/-- Coefficient of the normalized first moment. -/
def A1 (p h : ℝ) := 3*grad 3 p-(16-24*p)+h*(8/3-2*grad 3 p)

/-- Coefficient of the normalized second moment. -/
def A2 (p h : ℝ) := curvature p+12*h

/-- The third-order Taylor remainder has an exact rational coefficient. -/
theorem cubic_expansion (p u h : ℝ) :
    cubic u h-fraction h*(gSym 3 p+grad 3 p*(u-p)) =
      h*A0 p h+h*A1 p h*(u-p)+A2 p h*(u-p)^2+28/3*(u-p)^3 := by
  unfold cubic fraction A0 A1 A2 gSym grad curvature d1 d2
  norm_num only [Nat.cast_ofNat]
  ring

/-- Rescaled diagonal excess with its constant and linear scalar parts removed. -/
def residual (n : ℕ) (p : ℝ) (i : ℕ) :=
  n*(cost 3 n i-factor n*(gSym 3 p+grad 3 p*(position n i-p)))

/-- Exact decomposition in the first three normalized grid moments. -/
theorem residual_eq (hn : 0 < n) (p : ℝ) (i : ℕ) :
    residual n p i = A0 p (1/n)+A1 p (1/n)*term 1 n p i+
      A2 p (1/n)*term 2 n p i+28/3*term 3 n p i := by
  rw [residual,cubic_eq hn,show factor n = fraction (1/n) by unfold factor fraction;ring,
    cubic_expansion]
  norm_num only [term,Nat.reduceAdd,Nat.reduceDiv,position,centered]
  field_simp

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
