/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Short
public import Qatlib.Papers.OrderedInsert99.MainResults.FourierAB
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From normalized Laurent polynomials to the angular criterion
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}


variable [NeZero n]

/-- Real angular parametrization of a point on the unit circle. -/
def point (θ : ℝ) := Complex.exp ((θ:ℂ)*Complex.I)

theorem point_norm (θ : ℝ) : ‖point θ‖ = 1 := by simp [point]

theorem point_arg {z : ℂ} (hz : ‖z‖ = 1) : point z.arg = z := by
  simpa [point, hz] using Complex.norm_mul_exp_arg_mul_I z

theorem weight_point {j : ℕ} (hj : j ≠ 0) (θ : ℝ) :
    weight j (point θ) = 2 * Real.cos (j*θ) := by
  rw [weight, ite_eq_right hj, point, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
  have he : ((j:ℤ):ℂ)*(θ*Complex.I) = (((j:ℝ)*θ:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  have he' : ((-(j:ℤ):ℤ):ℂ)*(θ*Complex.I) = ((-((j:ℝ)*θ):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he, he', Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
    Real.cos_neg, two_mul]

omit [NeZero n] in
theorem positive_iff (v : Fin n → ℝ) :
    Positive v ↔ ∀ θ : ℝ, 0 ≤ (laurentEval v (point θ)).re := by
  refine ⟨fun h θ => h _ (point_norm θ), fun h z hz => ?_⟩
  simpa only [point_arg hz] using h z.arg

theorem eval_joined (v : Fin n → ℝ) (θ : ℝ) :
    (laurentEval (joined v) (point θ)).re = (laurentEval v (point θ)).re + B0fun n θ := by
  simp only [real_sum, joined, Pi.add_apply, add_mul, sum_add_distrib]
  congr 1
  let f := fun j : ℕ => (if j = 0 then 0 else ((n:ℝ)-2*j)/(2*n)) * weight j (point θ)
  change ∑ i : Fin n, f i.val = _
  rw [Fin.sum_univ_eq_sum_range, ← sum_range_add_sum_Ico f (NeZero.pos n)]
  have h : ∑ i ∈ range 1, f i = 0 := by simp [f]
  rw [h, zero_add]
  have hn : 0 < n := NeZero.pos n
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_Ico.mp hi).1
  have hi₀ : i ≠ 0 := by omega
  simp only [f, ite_eq_right hi₀, weight_point hi₀]
  field_simp

theorem two_condition (n : ℕ) [NeZero n] :
    exactTIProgram n 2 ↔ TwoQueryCondition n := by
  rw [two_iff, positive_iff]
  simp only [eval_joined, terminal_value, Complex.one_re, TwoQueryCondition]

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
