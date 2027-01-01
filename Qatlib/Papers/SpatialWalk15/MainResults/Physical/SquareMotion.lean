/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ExactWave
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transition law from a quadratic identity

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

/-- A quadratic relation on one initial vector already suffices for
exact exchange. The partner need not be orthogonal to the input. -/
theorem swing_of_square (ha : 0 < a) (he : op H (op H x) = (a:ℂ)^2 • x) :
    Swing H x (-((a:ℂ)⁻¹) • op H x) a := by
  have hp : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  constructor
  · rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hp,one_smul]
  rw [map_smul,he,smul_smul,neg_mul,sq,← mul_assoc,inv_mul_cancel₀ hp,one_mul]

/-- Observation after an arbitrary common energy shift, expressed in
terms of the initial overlap and centered Hamiltonian matrix element. -/
theorem square_read (ha : 0 < a)
    (he : op (shifted H d) (op (shifted H d) x) = (a:ℂ)^2 • x)
    (hx : ⟪w,x⟫_ℂ = (b:ℂ)) (hy : ⟪w,op (shifted H d) x⟫_ℂ = -(c:ℂ)) (t : ℝ) :
    ‖⟪w,walk H t x⟫_ℂ‖^2 =
      b^2 * Real.cos (a*t)^2 + (c/a)^2 * Real.sin (a*t)^2 := by
  have hz : ⟪w,-((a:ℂ)⁻¹) • op (shifted H d) x⟫_ℂ = ((c/a:ℝ):ℂ) := by
    rw [inner_smul_right,hy,neg_mul_neg,Complex.ofReal_div,div_eq_inv_mul]
  rw [phase_read _ _ _ _ d,(swing_of_square ha he).read hx hz]
  ring

/-- The two real columns of the centered orthogonal model. Input is
the second coordinate, and the target is the first. -/
def TwoColumns (H : Matrix V V ℂ) (w u : EuclideanSpace ℂ V) (g z : ℝ) :=
  op H w = -(z:ℂ) • w - (g:ℂ) • u ∧ op H u = -(g:ℂ) • w + (z:ℂ) • u

/-- The squared generator has one energy on this two-dimensional span. -/
theorem TwoColumns.square (h : TwoColumns H w u b c) (he : a^2 = c^2+b^2) :
    op H (op H u) = (a:ℂ)^2 • u := by
  have he' : (a:ℂ)^2 = (c:ℂ)^2+(b:ℂ)^2 := by exact_mod_cast he
  rw [h.2,map_add,map_smul,map_smul,h.1,h.2,he']
  module

/-- Orthogonal two-state transition with no factor of two lost in
the oscillation frequency. -/
theorem TwoColumns.sine (h : TwoColumns (shifted H d) w u b c)
    (hw : ‖w‖ = 1) (hu : ⟪w,u⟫_ℂ = 0) (ha : 0 < a)
    (he : a^2 = c^2+b^2) (t : ℝ) :
    ‖⟪w,walk H t u⟫_ℂ‖^2 = (b/a)^2*Real.sin (a*t)^2 := by
  have hf : ⟪w,op (shifted H d) u⟫_ℂ = -(b:ℂ) := by
    rw [h.2,inner_add_right,inner_smul_right,inner_smul_right,unit_inner hw,hu,
      mul_one,mul_zero,add_zero]
  rw [square_read ha (h.square he) (by simpa using hu : ⟪w,u⟫_ℂ = ((0:ℝ):ℂ)) hf]
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
