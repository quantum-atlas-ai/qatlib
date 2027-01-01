/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChainWave
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact two-direction evolution and real transition weights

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

open Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical (move stay move_weight stay_bound oscillation)

/-- Two vectors exchanged by minus the generator at rate a. No
orthogonality between the two vectors is required. -/
def Swing (H : Matrix V V ℂ) (x y : EuclideanSpace ℂ V) (a : ℝ) :=
  op H x = -(a:ℂ) • y ∧ op H y = -(a:ℂ) • x

/-- The full exponential on the first vector for arbitrary real time. -/
theorem Swing.exact (h : Swing H x y a) (t : ℝ) :
    walk H t x = stay a t • x + move a t • y := by
  have hl : op H (x+y) = ((-a:ℝ):ℂ) • (x+y) := by
    rw [map_add,h.1,h.2,Complex.ofReal_neg,smul_add,add_comm]
  have hr : op H (x-y) = (a:ℂ) • (x-y) := by
    rw [map_sub,h.1,h.2]
    module
  calc
    walk H t x = (2:ℂ)⁻¹ • (walk H t (x+y) + walk H t (x-y)) := by
      rw [map_add,map_sub]
      module
    _ = _ := by
      rw [eigen hl,eigen hr,stay,move]
      module

/-- The real and imaginary parts contribute separately to the squared
transition amplitude. -/
theorem norm_cartesian (a b : ℝ) :
    ‖(a:ℂ)+(b:ℂ)*Complex.I‖^2 = a^2+b^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [sq]

/-- Transition weight at an arbitrary observation vector with real
overlaps on both exchange partners. -/
theorem Swing.read (h : Swing H x y a) (hx : ⟪w,x⟫_ℂ = (b:ℂ))
    (hy : ⟪w,y⟫_ℂ = (c:ℂ)) (t : ℝ) :
    ‖⟪w,walk H t x⟫_ℂ‖^2 =
      (Real.cos (a*t)*b)^2 + (Real.sin (a*t)*c)^2 := by
  rw [h.exact,inner_add_right,inner_smul_right,inner_smul_right,hx,hy,
    (two_phases a t).1,(two_phases a t).2,← norm_cartesian]
  push_cast
  rw [mul_right_comm _ Complex.I]

/-- A right-angle input gives a single sine squared. -/
theorem Swing.transition (h : Swing H x y a) (hx : ⟪w,x⟫_ℂ = 0)
    (hy : ⟪w,y⟫_ℂ = (c:ℂ)) (t : ℝ) :
    ‖⟪w,walk H t x⟫_ℂ‖^2 = c^2*Real.sin (a*t)^2 := by
  rw [h.read (by simpa using hx : ⟪w,x⟫_ℂ = ((0:ℝ):ℂ)) hy]
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
