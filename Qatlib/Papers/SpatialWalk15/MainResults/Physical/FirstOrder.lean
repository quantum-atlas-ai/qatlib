/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ResidualGap
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PrintedLevels
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First-order compression with a second-order residual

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

open Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical (move stay)

/-- Centered first-order action on vectors in the range of the
unperturbed projector P. Only that restriction is used. -/
def compressed (P H : Matrix V V ℂ) (c : ℝ) := shifted (-(P*H)) c

/-- Formula for applying the compression to a vector. -/
theorem compressed_eval (P H : Matrix V V ℂ) (c : ℝ) (x : EuclideanSpace ℂ V) :
    op (compressed P H c) x = -(op P (op H x)) - (c:ℂ) • x := by
  rw [compressed,shifted_eval,map_neg,map_mul,_root_.neg_apply]
  rfl

/-- Finite estimates for comparison of the compression with the
whole operator. Parameter c centers the two levels and a is their
signed half-gap. The norm error in the free part is bounded by b. -/
structure FirstOrder (P H : Matrix V V ℂ) (c a b : ℝ) : Prop where
  /-- Self-adjointness of the physical generator. -/
  hermitian : (-(P+H)).IsHermitian
  /-- Nonnegative operator error budget. -/
  nonneg : 0 ≤ b
  /-- Action bound on the perturbation. -/
  error : ∀ x, ‖op H x‖ ≤ b*‖x‖
  /-- Bound on the common center correction. -/
  center : |c| ≤ b
  /-- Bound on the half-gap. -/
  rate : |a| ≤ 2*b

/-- The trial vector corrects the entire off-plane component. -/
theorem first_identity (hx : op A x = x) (hy : op (compressed A H c) x = -(a:ℂ) • y) :
    op (shifted (-(A+H)) (-1+c)) (trial H x) + (a:ℂ) • trial H y =
      (a:ℂ) • op H y - (c:ℂ) • op H x - op H (op H x) := by
  rw [compressed_eval] at hy
  have hu : op A (op H x) = (a:ℂ) • y - (c:ℂ) • x := by
    rw [neg_smul] at hy
    calc
      _ = -(-(op A (op H x)) - (c:ℂ) • x) - (c:ℂ) • x := by abel
      _ = _ := by rw [hy,neg_neg]
  rw [shifted_eval,map_neg,map_add,_root_.neg_apply,_root_.add_apply,trial,trial,
    map_add,map_add,hx,hu,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_one]
  module

/-- The corrected residual is at most four times the squared
operator error. -/
theorem FirstOrder.bound (h : FirstOrder A H c a b) (hx : op A x = x)
    (hy : op (compressed A H c) x = -(a:ℂ) • y) (hu : ‖x‖ = 1) (hv : ‖y‖ = 1) :
    ‖op (shifted (-(A+H)) (-1+c)) (trial H x) + (a:ℂ) • trial H y‖ ≤ 4*b^2 := by
  have hb := h.nonneg
  have he := h.error x
  have hf := h.error y
  rw [hu,mul_one] at he
  rw [hv,mul_one] at hf
  rw [first_identity hx hy]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (h.error _)).trans ?_)
  rw [scale_norm,scale_norm]
  have h₁ := mul_le_mul h.rate hf (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul h.center he (norm_nonneg _) hb
  linarith [mul_le_mul_of_nonneg_left he hb]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
