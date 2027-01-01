/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Asymptotic
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Success
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cubic uniform adiabatic error numerator for the linear schedule
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}

open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator
variable {T c : ℝ}

/-- Exact cube of the reciprocal critical scale. -/
theorem inverse_cube (n : ℕ) : (core n)⁻¹^3 = N n := by
  rw [inv_pow,← one_div,div_eq_iff (pow_pos (core_pos n) _).ne']
  exact (core_cube n).symm

/-- The squared inverse critical scale is no larger than the total number of spins. -/
theorem inverse_square (n : ℕ) : (core n)⁻¹^2 ≤ N n := by
  have hp := core_pos n
  have hh : 1 ≤ (core n)⁻¹ := by
    rw [← one_div,le_div_iff₀ hp,one_mul]
    exact core_le_one n
  exact (pow_le_pow_right₀ hh (by decide : 2 ≤ 3)).trans_eq (inverse_cube n)

/-- A gap lower bound at the correct scale bounds the coefficient
of inverse duration by a cubic polynomial. -/
theorem cubic_cost (hn : 1 ≤ n) (hc : 0 < c) (hl : core n ≤ c*bushGap n) :
    Data.cost (path n).g ‖(path n).B‖ ≤ (12*c^2+432*c^3)*N n^3 := by
  have hg := original_bush_positive n
  have he := core_pos n
  have hh := size_pos n
  have ht : (bushGap n)⁻¹ ≤ c*(core n)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ he,inv_mul_le_iff₀ hg,mul_comm]
    exact hl
  have hv := velocity_bound hn
  change Data.cost (bushGap n) ‖velocity n‖ ≤ _
  have h₂ : (bushGap n)⁻¹^2 ≤ c^2*N n := by
    refine (pow_le_pow_left₀ (by positivity) ht 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (inverse_square _) (sq_nonneg _)
  have h₃ : (bushGap n)⁻¹^3 ≤ c^3*N n := by
    refine (pow_le_pow_left₀ (by positivity) ht 3).trans_eq ?_
    rw [mul_pow,inverse_cube]
  unfold Data.cost
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 4)) hv (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 48))
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_size n) (by decide : 2 ≤ 3)) (sq_nonneg c)]

/-- One prefactor works for all large sizes for the actual velocity
and the true minimum over the closed interval. -/
theorem error_numerator : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    Data.cost (path n).g ‖(path n).B‖ ≤ c*N n^3 := by
  obtain ⟨K,hK,he⟩ := minimum_lower
  refine ⟨12*K^2+432*K^3,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with n hn ht
  exact cubic_cost ht hK hn

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
