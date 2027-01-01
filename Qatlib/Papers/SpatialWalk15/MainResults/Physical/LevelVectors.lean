/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SplitLevel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed eigenvectors in the two-state model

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

/-- A real linear combination in the two-dimensional plane. -/
def plane (w u : EuclideanSpace ℂ V) (a b : ℝ) := (a:ℂ) • w + (b:ℂ) • u

omit [DecidableEq V] in
/-- Norm of a real two-coordinate vector. -/
theorem plane_norm (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (ho : ⟪w,u⟫_ℂ = 0) (a b : ℝ) :
    ‖plane w u a b‖ = Real.sqrt (a^2+b^2) := by
  have he : ‖plane w u a b‖^2 = a^2+b^2 := by
    rw [plane,norm_add_sq (𝕜 := ℂ),inner_smul_left,inner_smul_right,ho,mul_zero,mul_zero,
      map_zero,scale_norm,scale_norm,hw,hu,mul_one,mul_one,sq_abs,sq_abs]
    ring
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

/-- Action on an arbitrary coordinate combination. -/
theorem TwoColumns.act (h : TwoColumns H w u b c) (r q : ℝ) :
    op H (plane w u r q) = plane w u (-c*r-b*q) (-b*r+c*q) := by
  rw [plane,plane,map_add,map_smul,map_smul,h.1,h.2]
  push_cast
  module

omit [Fintype V] [DecidableEq V] in
/-- Real homogeneity in the two coordinates. -/
theorem plane_multiple (w u : EuclideanSpace ℂ V) (a b c : ℝ) :
    (a:ℂ) • plane w u b c = plane w u (a*b) (a*c) := by
  rw [plane,plane,Complex.ofReal_mul,Complex.ofReal_mul,smul_add,smul_smul,smul_smul]

/-- Higher level of the centered matrix, corresponding to equation 55. -/
theorem TwoColumns.upper (h : TwoColumns H w u b c) (he : a^2 = c^2+b^2) :
    op H (plane w u b (-(c+a))) = (a:ℂ) • plane w u b (-(c+a)) := by
  rw [h.act,plane_multiple]
  congr 1 <;> linarith

/-- Lower level, corresponding to equation 56. -/
theorem TwoColumns.lower (h : TwoColumns H w u b c) (he : a^2 = c^2+b^2) :
    op H (plane w u (c+a) b) = ((-a:ℝ):ℂ) • plane w u (c+a) b := by
  rw [h.act,plane_multiple]
  congr 1 <;> linarith

/-- Recover a normalized eigenvector and its unshifted energy. -/
theorem recover_level (he : op (shifted H b) x = (a:ℂ) • x) (hx : ‖x‖ = c)
    (hc : 0 < c) :
    ‖((c:ℂ)⁻¹) • x‖ = 1 ∧ op H (((c:ℂ)⁻¹) • x) =
      ((b+a:ℝ):ℂ) • (((c:ℂ)⁻¹) • x) := by
  constructor
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,hx,
      inv_mul_cancel₀ hc.ne']
  rw [shifted_eval,sub_eq_iff_eq_add] at he
  rw [map_smul,he,Complex.ofReal_add]
  module

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
