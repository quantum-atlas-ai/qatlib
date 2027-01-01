/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Isolated
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounds for the quadratic form of the complementary inverse

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


omit [DecidableEq V] in
/-- Real part of the inner product is at most the product of the two norms. -/
theorem inner_bound (x y : EuclideanSpace ℂ V) : (⟪x,y⟫_ℂ).re ≤ ‖x‖*‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The energy form associated to the perpendicular resolvent. -/
def form (H : Matrix V V ℂ) (z : EuclideanSpace ℂ V) := (⟪loss H z,z⟫_ℂ).re

/-- The full scalar product equals this real number. -/
theorem form_eq (hh : H.IsHermitian) (z : EuclideanSpace ℂ V) :
    ⟪loss H z,z⟫_ℂ = (form H z:ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [inner_conj_symm,dual hh]

/-- Evaluate the form without phases. -/
theorem form_value (H : Matrix V V ℂ) (z : EuclideanSpace ℂ V) :
    form H z = ‖z‖^2 - (⟪z,op H z⟫_ℂ).re := by
  unfold form
  rw [loss,inner_sub_left,inner_self_eq_norm_sq_to_K,Complex.sub_re,
    ← inner_conj_symm (op H z) z,Complex.conj_re]
  simp [pow_two]

/-- The gap controls the two possible normalizations of the form. -/
theorem Gap.lower (h : Gap H s c) (hz : ⟪s,z⟫_ℂ = 0) :
    (1-c)*‖z‖^2 ≤ form H z := by
  rw [form_value]
  nlinarith [inner_bound z (op H z),mul_le_mul_of_nonneg_left (h.off hz) (norm_nonneg z)]

/-- For u=(I−H)z, the mean inverse gap lies between the reciprocals
of 1+c and 1−c. This also handles zero spectral weights. -/
theorem Gap.sandwich (h : Gap H s c) (hz : ⟪s,z⟫_ℂ = 0) :
    ‖loss H z‖^2 ≤ (1+c)*form H z ∧ (1-c)*form H z ≤ ‖loss H z‖^2 := by
  have hp := sub_pos.mpr h.bounds.2
  have he := h.off hz
  constructor
  · have hi : -(c*‖z‖^2) ≤ (⟪z,op H z⟫_ℂ).re := by
      have hn := inner_bound z (-(op H z))
      rw [inner_neg_right,Complex.neg_re,norm_neg] at hn
      nlinarith [mul_le_mul_of_nonneg_left he (norm_nonneg z)]
    have hs := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans he)).mpr he
    rw [form_value,loss,norm_sub_sq (𝕜 := ℂ)]
    change ‖z‖^2 - 2*(⟪z,op H z⟫_ℂ).re + _ ≤ _
    linarith [mul_le_mul_of_nonneg_left hi hp.le]
  · have hi : form H z ≤ ‖loss H z‖*‖z‖ := inner_bound _ _
    have hw := mul_le_mul_of_nonneg_left (h.inverse_bound hz).1 (norm_nonneg (loss H z))
    linarith [mul_le_mul_of_nonneg_left hi hp.le]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
