/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Oscillatory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Corrected exchange directions for the dense graph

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

/-- The energy frame with two rank-one terms and an additive fluctuation. -/
def pairFrame (H : Matrix V V ℂ) (s w : EuclideanSpace ℂ V) :=
  1 - target s - target w - H

omit [Fintype V] in
/-- An exchange of the two rays leaves the frame unchanged. -/
theorem pair_swap (H : Matrix V V ℂ) (s w : EuclideanSpace ℂ V) :
    pairFrame H s w = pairFrame H w s := by rw [pairFrame,pairFrame,sub_right_comm (1 : Matrix V V ℂ)]

omit [Fintype V] in
/-- The frame is an actual Hermitian generator. -/
theorem pair_hermitian (h : H.IsHermitian) (s w : EuclideanSpace ℂ V) :
    (pairFrame H s w).IsHermitian :=
  ((Matrix.isHermitian_one.sub (target_hermitian s)).sub (target_hermitian w)).sub h

/-- Add one step of the centered adjacency to a trial ray. -/
def trial (H : Matrix V V ℂ) (x : EuclideanSpace ℂ V) := x + op H x

/-- The linear correction costs at most the operator deviation in norm. -/
theorem trial_close (h : ∀ x, ‖op H x‖ ≤ b*‖x‖) (hs : ‖s‖ = 1) :
    ‖trial H s - s‖ ≤ b := by
  rw [trial,add_sub_cancel_left]
  simpa only [hs,mul_one] using h s

/-- Apply the full generator, with no restriction on its input. -/
theorem pair_apply (H : Matrix V V ℂ) (s w x : EuclideanSpace ℂ V) :
    op (pairFrame H s w) x = x - ⟪s,x⟫_ℂ • s - ⟪w,x⟫_ℂ • w - op H x := by
  rw [pairFrame,map_sub,map_sub,map_sub,map_one,_root_.sub_apply,_root_.sub_apply,
    _root_.sub_apply,apply_target,apply_target]
  rfl

/-- Exact residual formula after correction, with no projection of the
actual evolution onto a trial space. -/
theorem trial_equation (H : Matrix V V ℂ) (hs : ‖s‖ = 1) (he : ⟪w,s⟫_ℂ = (a:ℂ)) :
    op (pairFrame H s w) (trial H s) + (a:ℂ) • trial H w =
      (a:ℂ) • op H w - ⟪s,op H s⟫_ℂ • s - ⟪w,op H s⟫_ℂ • w - op H (op H s) := by
  rw [pair_apply,trial,trial,inner_add_right,inner_add_right,unit_inner hs,he,map_add]
  module

/-- A quadratic operator error plus three first-order contributions
already reduced by the small initial overlap. -/
theorem trial_bound (h : ∀ x, ‖op H x‖ ≤ b*‖x‖) (hb : 0 ≤ b)
    (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (ha : 0 ≤ a) (he : ⟪w,s⟫_ℂ = (a:ℂ))
    (hu : ‖⟪s,op H s⟫_ℂ‖ ≤ a*b) (hv : ‖⟪w,op H s⟫_ℂ‖ ≤ a*b) :
    ‖op (pairFrame H s w) (trial H s) + (a:ℂ) • trial H w‖ ≤ 3*a*b+b^2 := by
  have h₁ : ‖op H w‖ ≤ b := by simpa only [hw,mul_one] using h w
  have h₂ : ‖op H s‖ ≤ b := by simpa only [hs,mul_one] using h s
  have h₃ := (h _).trans (mul_le_mul_of_nonneg_left h₂ hb)
  rw [trial_equation H hs he]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) h₃).trans ?_)
  rw [scale_norm,abs_of_nonneg ha,norm_smul,norm_smul,hs,hw,mul_one,mul_one]
  linarith [mul_le_mul_of_nonneg_left h₁ ha]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
