/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Detuning
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rotating the two detuned residual equations

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}

/-- Direction paired with the initial state for the detuned exchange.
It need not be orthogonal to the initial vector. -/
def mixture (q : ℝ) (x y : EuclideanSpace ℂ V) :=
  (share q:ℂ) • ((q:ℂ) • x + y)

/-- Conditions on an approximate two-dimensional model in the original
Hilbert space. The diagonal difference is twice c times q. -/
def Detuned (H : Matrix V V ℂ) (E c q ε : ℝ) (x y : EuclideanSpace ℂ V) :=
  ‖op H x - (E:ℂ) • x + (c:ℂ) • y‖ ≤ ε ∧
  ‖op H y - (E:ℂ) • y + (c:ℂ) • x - ((2*c*q:ℝ):ℂ) • y‖ ≤ ε

/-- The forward residual is unchanged after rotating the second vector. -/
theorem Detuned.forward (h : Detuned H E c q ε x y) :
    ‖op H x - ((E+c*q:ℝ):ℂ) • x + ((c*stretch q:ℝ):ℂ) • mixture q x y‖ ≤ ε := by
  have hs : ((c*stretch q:ℝ):ℂ) * share q = c := by
    rw [← Complex.ofReal_mul,mul_assoc,stretch_share,mul_one]
  rw [mixture,← mul_smul,hs]
  convert h.1 using 2
  push_cast
  module

/-- The reverse residual is a linear combination with coefficients of
magnitude at most one. -/
theorem Detuned.backward (h : Detuned H E c q ε x y) :
    ‖op H (mixture q x y) - ((E+c*q:ℝ):ℂ) • mixture q x y +
      ((c*stretch q:ℝ):ℂ) • x‖ ≤ ε + ε := by
  have ht : op H (mixture q x y) - ((E+c*q:ℝ):ℂ) • mixture q x y +
      ((c*stretch q:ℝ):ℂ) • x =
    ((q*share q:ℝ):ℂ) • (op H x - (E:ℂ) • x + (c:ℂ) • y) +
    (share q:ℂ) • (op H y - (E:ℂ) • y + (c:ℂ) • x - ((2*c*q:ℝ):ℂ) • y) := by
    rw [mixture,map_smul,map_add,map_smul,← stretch_value q]
    push_cast
    module
  rw [ht]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (diagonal_le q)).trans h.1
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (share_pos q)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (share_le q)).trans h.2

/-- Residual on the lower energy combination. -/
theorem Detuned.lower (h : Detuned H E c q ε x y) :
    ‖op H (x + mixture q x y) -
      ((E+c*q-c*stretch q:ℝ):ℂ) • (x + mixture q x y)‖ ≤ 3*ε := by
  have he := (norm_add_le _ _).trans (add_le_add h.forward h.backward)
  rw [show 3*ε = ε+(ε+ε) by ring]
  convert he using 2
  rw [map_add]
  push_cast
  module

/-- Residual on the upper energy combination. -/
theorem Detuned.upper (h : Detuned H E c q ε x y) :
    ‖op H (x - mixture q x y) -
      ((E+c*q+c*stretch q:ℝ):ℂ) • (x - mixture q x y)‖ ≤ 3*ε := by
  have he := (norm_sub_le _ _).trans (add_le_add h.forward h.backward)
  rw [show 3*ε = ε+(ε+ε) by ring]
  convert he using 2
  rw [map_sub]
  push_cast
  module

end Qatlib.Papers.WongMultimark16.Search.Physical
