/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Calibration
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit normalized terminal direction and clock bounds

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


/-- The normalized complementary solution. -/
def direction (z : EuclideanSpace ℂ V) := ((‖z‖:ℂ)⁻¹) • z

/-- Normalization of the solution of the inverse equation. -/
theorem Prepared.direction_unit (h : Prepared H s w z c ε) : ‖direction z‖ = 1 := by
  rw [direction,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ h.positive.2.ne']

/-- The terminal direction is orthogonal to the initial state. -/
theorem Prepared.direction_off (h : Prepared H s w z c ε) : ⟪s,direction z⟫_ℂ = 0 := by
  rw [direction,inner_smul_right,h.normal,mul_zero]

/-- Its real overlap with the target equals the amplitude defined by the form. -/
theorem Prepared.direction_target (h : Prepared H s w z c ε) :
    ⟪w,direction z⟫_ℂ = (amplitude H z:ℂ) := by
  rw [direction,inner_smul_right,h.energy_inner,amplitude,Complex.ofReal_div,
    div_eq_mul_inv,mul_comm]

/-- The actual amplitude is at most one. -/
theorem Prepared.amp_le (h : Prepared H s w z c ε) : amplitude H z ≤ 1 := by
  have he := norm_inner_le_norm (𝕜 := ℂ) w (direction z)
  rwa [h.direction_target,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.amp_pos,
    h.unit,h.direction_unit,one_mul] at he

/-- A convenient positive lower bound uniform in the overlap. -/
theorem Prepared.amp_lower (h : Prepared H s w z c ε) :
    (1-c)/2 ≤ amplitude H z := by
  obtain ⟨hc,hl⟩ := h.gap.bounds
  apply (sq_le_sq₀ (by linarith) h.amp_pos.le).mp
  refine le_trans ?_ h.amp_sq
  rw [floorProb,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ht : (1-c)*(1+c)/4 ≤ 1-ε^2 := by nlinarith [sq_nonneg c,h.small.1,h.small.2]
  linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hl.le)]

/-- The normalized inverse equation has a controlled right-hand side. -/
theorem Prepared.direction_eq (h : Prepared H s w z c ε) :
    loss H (direction z) = (‖z‖:ℂ)⁻¹ • rest s w ε := by
  rw [← h.image,loss,loss,direction,map_smul,smul_sub]

/-- The complementary equation evaluated in the normalized direction. -/
theorem Prepared.direction_cost (h : Prepared H s w z c ε) : ‖loss H (direction z)‖ ≤ 2 := by
  have he := (h.gap.inverse_bound h.direction_off).2
  rw [h.direction_unit] at he
  linarith [h.gap.bounds.2]

/-- The part of the start state used to correct the exchange equations. -/
def adjustment (s w z : EuclideanSpace ℂ V) (H : Matrix V V ℂ) (ε : ℝ) :=
  rest s w ε - (amplitude H z:ℂ) • direction z

/-- The forcing term is perpendicular to both principal directions. -/
theorem Prepared.adjustment_off (h : Prepared H s w z c ε) :
    ⟪s,adjustment s w z H ε⟫_ℂ = 0 ∧ ⟪z,adjustment s w z H ε⟫_ℂ = 0 := by
  constructor
  · rw [adjustment,← h.image,inner_sub_right,h.gap.image,inner_smul_right,h.direction_off,
      mul_zero,sub_zero]
  have he : ⟪z,z⟫_ℂ = (‖z‖:ℂ)^2 := inner_self_eq_norm_sq_to_K z
  have hn := h.positive.2.ne'
  have hu : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [adjustment,inner_sub_right,inner_smul_right,rest,inner_sub_right,inner_smul_right,
    ← inner_conj_symm z w,h.energy_inner,Complex.conj_ofReal,← inner_conj_symm z s,h.normal,
    map_zero,mul_zero,sub_zero,direction,inner_smul_right,he,
    amplitude,Complex.ofReal_div]
  field_simp
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
