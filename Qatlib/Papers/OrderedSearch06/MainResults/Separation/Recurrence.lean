/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer sampling of a point on the circle for the dual feasibility test
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

variable {D : ℕ} {x : ℤ}

/-- Choose the point on the upper semicircle with real part `x/D`.
All rational inequalities are checked before using this interpretation. -/
def point (D : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (Real.arccos ((x : ℝ) / D) * Complex.I)

/-- The algebraic sample index specifies a point of unit modulus. -/
theorem point_norm (D : ℕ) (x : ℤ) : ‖point D x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Exact real coordinate of the sample, including the two endpoints. -/
theorem point_re (hd : 0 < D) (hx : |x| ≤ (D : ℤ)) :
    (point D x).re = (x : ℝ) / D := by
  have hp : (0 : ℝ) < D := by exact_mod_cast hd
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rw [point, Complex.exp_ofReal_mul_I_re]
  apply Real.cos_arccos
  · rw [le_div_iff₀ hp, neg_one_mul]
    exact_mod_cast hl
  · rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast hu

/-- Fixed-precision Chebyshev recurrence, with output scaled by `D`.
Each step takes one Euclidean quotient, also for negative numerators. -/
def sample (D : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => D
  | 1 => x
  | j+2 => (2*x*sample D x (j+1)) / D - sample D x j

/-- The error of a single step is bounded by one unit in the last place. -/
theorem step_error (hd : 0 < D) (x : ℤ) (j : ℕ) :
    |(sample D x (j+2) : ℝ) - 2 * ((x : ℝ) / D) * sample D x (j+1) + sample D x j| ≤ 1 := by
  let a := 2*x*sample D x (j+1)
  have hz : 0 < (D : ℤ) := by exact_mod_cast hd
  have hp : (0 : ℝ) < D := by exact_mod_cast hd
  have hlo : (0 : ℝ) ≤ (↑(a % D) : ℝ) := by exact_mod_cast Int.emod_nonneg a hz.ne'
  have hhi : (↑(a % D) : ℝ) < D := by exact_mod_cast Int.emod_lt_of_pos a hz
  have he : ((a % D : ℤ) : ℝ) + D * (↑(a / D) : ℝ) = a := by
    exact_mod_cast Int.emod_add_mul_ediv a (D : ℤ)
  have heq : (sample D x (j+2) : ℝ) - 2 * ((x : ℝ) / D) * sample D x (j+1) +
      sample D x j = -((a % D : ℤ) : ℝ) / D := by
    rw [sample,Int.cast_sub]
    change (↑(a / D) : ℝ) - _ - _ + _ = _
    rw [eq_div_iff hp.ne']
    have ha : (a : ℝ) = 2 * x * sample D x (j+1) := by simp [a]
    field_simp
    linarith only [he,ha]
  rw [heq,abs_div,abs_neg,abs_of_nonneg hlo,abs_of_pos hp]
  exact (div_le_one hp).mpr hhi.le

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
