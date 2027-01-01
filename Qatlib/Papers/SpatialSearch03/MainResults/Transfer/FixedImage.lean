/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Leak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Coordinate bounds independent of the elapsed walk time

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

/-- The image under the fixed Hamiltonian evolves from the image of
the uniform state. Every coordinate is therefore at most 1/√N. -/
theorem image_bound (γ : ℝ) (w : V n d) (t : ℝ) (x : V n d) :
    ‖(H γ w *ᵥ evolved γ w t) x‖ ≤ (Real.sqrt ((n:ℝ)^d))⁻¹ := by
  let U := HamiltonianEvolution (H γ w) t
  have hc : H γ w * U = U * H γ w :=
    ((Commute.refl (H γ w)).smul_right (-Complex.I * (t:ℂ))).exp_right.eq
  have hv : Normalized (U *ᵥ Ket w) :=
    normalized_applyGate (hamiltonianEvolution_unitary (H_hermitian γ w) t) (normalized_ket w)
  change ‖(H γ w *ᵥ (U *ᵥ Uniform (V n d))) x‖ ≤ _
  rw [mulVec_mulVec,hc,← mulVec_mulVec,H_uniform,mulVec_smul,Pi.smul_apply,smul_eq_mul,
    norm_mul,norm_neg,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos n d)]
  exact mul_le_of_le_one_right (inv_pos.mpr (scale_pos n d)).le (coordinate_unit hv x)

/-- A small hopping rate limits the amplitude attainable at the mark. -/
theorem mark_cap (γ : ℝ) (w : V n d) (t : ℝ) :
    ‖evolved γ w t w‖ ≤ (Real.sqrt ((n:ℝ)^d))⁻¹ + |γ| * (4*d) := by
  have hx := image_bound γ w t w
  rw [H_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    show Ket w w = 1 by simp,mul_one] at hx
  have he := (abs_norm_sub_norm_le _ _).trans hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at he
  have hl := stencil_bound _ (coordinate_unit (evolved_normalized γ w t)) w
  rw [mul_one] at hl
  linarith [(abs_le.mp he).1,mul_le_mul_of_nonneg_left hl (abs_nonneg γ)]

/-- Conversely, high marked probability and a small tail force a
small hopping rate, by testing the adjacent component. -/
theorem hopping_cap (hn : 1 < n) (hd : 0 < d) (γ : ℝ) (w : V n d) (t : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hf : 1-r^2 ≤ ‖evolved γ w t w‖^2) :
    |γ| * ‖evolved γ w t w‖ ≤ (Real.sqrt ((n:ℝ)^d))⁻¹ + |γ| * (4*d*r) := by
  let j : Fin d := ⟨0,hd⟩
  have hx := image_bound γ w t (w+step n j)
  rw [H_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    show Ket w (w+step n j) = 0 by
      simp [Qatlib.Foundations.PureStateMath.Ket,step_distinct hn w j],
    mul_zero,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hx
  have hu := neighbor_cost hn w j (evolved_normalized γ w t) hr hf
  linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg γ)]

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
