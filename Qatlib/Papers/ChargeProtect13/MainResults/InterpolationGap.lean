/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sharp gap bound for the charge-breaking interpolation

The 4D continuum symbol in [the fixed preprint](https://arxiv.org/pdf/1301.5339v1)
has mass coefficient cos(λ) + ‖k‖² and pairing coefficient sin(λ).
This file treats the squared energy after the Clifford reduction in Eq. (7).
The same endpoint momentum is available in the two coordinate restrictions
on p. 4.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.ChargeProtect13.MainResults

/-- Squared Euclidean length of the real four-component continuum momentum. -/
noncomputable def momentumNormSq (k : Fin 4 → ℝ) : ℝ :=
  ∑ i, k i ^ 2

/-- The scalar squared energy after the Clifford and Nambu anticommutators cancel. -/
noncomputable def squaredEnergy (lambda : ℝ) (k : Fin 4 → ℝ) : ℝ :=
  (Real.cos lambda + momentumNormSq k) ^ 2 + momentumNormSq k + Real.sin lambda ^ 2

/-- The nonnegative energy magnitude, measured relative to the zero-energy line. -/
noncomputable def energyMagnitude (lambda : ℝ) (k : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (squaredEnergy lambda k)

/-- Subtracting the sharp constant splits the squared energy into two nonnegative terms. -/
theorem squared_energy_sub_sharp (lambda : ℝ) (k : Fin 4 → ℝ) :
    squaredEnergy lambda k - 3 / 4 =
      (momentumNormSq k - 1 / 2) ^ 2 + 2 * momentumNormSq k * (1 + Real.cos lambda) := by
  unfold squaredEnergy
  nlinarith [Real.sin_sq_add_cos_sq lambda]

/-- The interpolation has squared energy at least three quarters at every momentum and parameter. -/
theorem squared_energy_lower (lambda : ℝ) (k : Fin 4 → ℝ) :
    3 / 4 ≤ squaredEnergy lambda k := by
  have hr : 0 ≤ momentumNormSq k := by
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (k i)
  have hc : 0 ≤ 1 + Real.cos lambda := by
    linarith [Real.neg_one_le_cos lambda]
  have hproduct : 0 ≤ 2 * momentumNormSq k * (1 + Real.cos lambda) :=
    mul_nonneg (mul_nonneg (by norm_num) hr) hc
  have hsub : 0 ≤ squaredEnergy lambda k - 3 / 4 := by
    rw [squared_energy_sub_sharp]
    exact add_nonneg (sq_nonneg _) hproduct
  exact sub_nonneg.mp hsub

/-- The positive energy branch stays a fixed distance of at least sqrt(3/4) from zero. -/
theorem energy_magnitude_lower (lambda : ℝ) (k : Fin 4 → ℝ) :
    Real.sqrt (3 / 4) ≤ energyMagnitude lambda k ∧ 0 < energyMagnitude lambda k := by
  have h := Real.sqrt_le_sqrt (squared_energy_lower lambda k)
  exact ⟨h, (Real.sqrt_pos.2 (by norm_num)).trans_le h⟩

/-- The endpoint momentum uses only the fourth physical component. -/
noncomputable def endpointMomentum (i : Fin 4) : ℝ :=
  if i = 3 then Real.sqrt (1 / 2) else 0

/-- The endpoint momentum has actual squared Euclidean length one half. -/
theorem endpoint_momentum_norm_sq :
    momentumNormSq endpointMomentum = 1 / 2 := by
  have hterm (i : Fin 4) :
      endpointMomentum i ^ 2 = if i = 3 then (1 / 2 : ℝ) else 0 := by
    unfold endpointMomentum
    split
    · exact Real.sq_sqrt (by norm_num)
    · norm_num
  simp [momentumNormSq, hterm]

/-- The same endpoint momentum lies in both coordinate reductions on p. 4. -/
theorem endpoint_momentum_restrictions :
    endpointMomentum 0 = 0 ∧ endpointMomentum 1 = 0 ∧ endpointMomentum 2 = 0 := by
  norm_num [endpointMomentum]

/-- The admissible endpoint attains three quarters and violates the printed bound. -/
theorem sharp_endpoint :
    Real.pi ∈ Set.Icc (0 : ℝ) Real.pi ∧
    squaredEnergy Real.pi endpointMomentum = 3 / 4 ∧
    squaredEnergy Real.pi endpointMomentum < 1 := by
  have h : squaredEnergy Real.pi endpointMomentum = 3 / 4 := by
    rw [squaredEnergy, endpoint_momentum_norm_sq, Real.cos_pi, Real.sin_pi]
    norm_num
  exact ⟨⟨Real.pi_pos.le, le_rfl⟩, h, h.trans_lt (by norm_num)⟩

/-- Three quarters is the attained minimum of the squared energy on the stated physical domain. -/
theorem squared_energy_minimum :
    IsLeast {e : ℝ | ∃ lambda ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k : Fin 4 → ℝ,
      squaredEnergy lambda k = e} (3 / 4) := by
  refine ⟨⟨Real.pi, sharp_endpoint.1, endpointMomentum, sharp_endpoint.2.1⟩, ?_⟩
  rintro e ⟨lambda, _, k, rfl⟩
  exact squared_energy_lower lambda k

end Qatlib.Papers.ChargeProtect13.MainResults
