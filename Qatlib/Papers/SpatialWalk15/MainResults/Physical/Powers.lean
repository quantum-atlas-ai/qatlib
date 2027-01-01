/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating the top contribution in short return estimates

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

/-- A one-step norm estimate for a matrix close to a projector. -/
theorem NearProjector.contract (h : NearProjector H s b) (x : EuclideanSpace ℂ V) :
    ‖op H x‖ ≤ (1+b)*‖x‖ := by
  have he := norm_inner_le_norm (𝕜 := ℂ) s x
  rw [h.2.1,one_mul] at he
  have ht := norm_le_norm_sub_add (op H x) (⟪s,x⟫_ℂ • s)
  rw [norm_smul,h.2.1,mul_one] at ht
  linarith [h.2.2.2 x]

/-- The orthogonal complement of any unit eigenstate is invariant. -/
theorem Principal.orthogonal (h : Principal H v a) (hx : ⟪v,x⟫_ℂ = 0) :
    ⟪v,op H x⟫_ℂ = 0 := by
  rw [← test_hermitian h.1,h.2.2.1,inner_smul_left,hx,mul_zero]

/-- Operator bound for every power on the complementary space. -/
theorem Aligned.power_off (h : Aligned H s v a t b) (hx : ⟪v,x⟫_ℂ = 0) (k : ℕ) :
    ‖op (H^k) x‖ ≤ (5*b)^k*‖x‖ := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,map_one,pow_zero,one_mul]
    exact le_rfl
  | succ k ih =>
    rw [pow_succ,map_mul,pow_succ,mul_assoc]
    have hb := h.levels.1
    exact (ih (h.2.1.orthogonal hx)).trans
      (mul_le_mul_of_nonneg_left (h.off hx) (by positivity))

/-- Only the small initial weight multiplies the contribution from
the top eigenvalue. This is stronger than the operator bound alone. -/
theorem Aligned.site_power (h : Aligned H s v a t b) (hx : ‖x‖ = 1) (k : ℕ) :
    ‖op (H^k) x‖ ≤ (5*b)^k*2 + ‖⟪v,x⟫_ℂ‖*2^k := by
  let y := x-⟪v,x⟫_ℂ • v
  have hv := h.2.1.2.1
  have hz : ⟪v,y⟫_ℂ = 0 := by
    rw [show y = x-⟪v,x⟫_ℂ • v from rfl,inner_sub_right,inner_smul_right,unit_inner hv,
      mul_one,sub_self]
  have hn : ‖y‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have he := norm_inner_le_norm (𝕜 := ℂ) v x
    rw [hv,hx,mul_one] at he
    rw [hx,norm_smul,hv,mul_one]
    linarith
  have hb := h.levels.1
  have ht := h.2.2.2.2.2.2
  have hu : ∀ z, ‖op H z‖ ≤ 2*‖z‖ := fun z =>
    (h.1.contract z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have he : op (H^k) x = op (H^k) y + ⟪v,x⟫_ℂ • op (H^k) v := by
    unfold y
    rw [map_sub,map_smul,sub_add_cancel]
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((h.power_off hz k).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))) ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (coordinate_power (by norm_num) hu hv k) (norm_nonneg _)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
