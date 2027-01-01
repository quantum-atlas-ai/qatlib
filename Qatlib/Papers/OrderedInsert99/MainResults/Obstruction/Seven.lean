/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Obstruction.Sum
public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.Small
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sharp two-query cutoff at six positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Obstruction

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}


open Real (sin cos)

theorem gap {x : ℝ} (hx : 0 < x) (hu : x ≤ 9/16) :
    279/1000 ≤ cos x - sin x := by
  have hs : x ^ 2 ≤ (9/16:ℝ)^2 := pow_le_pow_left₀ hx.le hu _
  linarith only [Real.one_sub_sq_div_two_le_cos (x := x), Real.sin_le hx.le, hs, hu]

theorem sine {x : ℝ} (hx : 0 < x) (hu : x ≤ 9/16) :
    947 / 1000 * x ≤ sin x := by
  have hs : x ^ 2 ≤ (9/16:ℝ)^2 := pow_le_pow_left₀ hx.le hu _
  linarith only [mul_le_mul_of_nonneg_right hs hx.le, Real.sin_ge_sub_cube hx.le, hx]

theorem violation {n x : ℝ} (hn : 7 ≤ n) (h : n*x = 5*pi/4) :
    1 < n*sin x*(cos x - sin x) := by
  have hn' : 0 < n := by linarith
  have hx : 0 < x := pos_of_mul_pos_right (by rw [h]; positivity : 0 < n*x) hn'.le
  have hu : x ≤ 9/16 := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [h, hn, Real.pi_lt_d2]
  have hs : 947/1000 * (5*pi/4) ≤ n*sin x := by
    rw [← h]
    linarith only [mul_le_mul_of_nonneg_left (sine hx hu) hn'.le]
  have hsn : 0 ≤ n*sin x := le_trans (by positivity) hs
  have hprod := mul_le_mul hs (gap hx hu) (by norm_num) hsn
  linarith only [hprod, Real.pi_gt_d2]

theorem witness (n : ℕ) [NeZero n] (hn : 7 ≤ n) :
    1 + B0fun n (2*(5*pi/4/n)) < 0 := by
  let x : ℝ := 5*pi/4/n
  have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hx : n*x = 5*pi/4 := mul_div_cancel₀ _ hn₀.ne'
  have ht : 2*n*x = pi/2+2*pi := by linarith only [hx]
  have h := cosine_formula n x
  rw [ht, Real.cos_add_two_pi, Real.cos_pi_div_two,
    show pi/2+2*pi-x = pi/2-x+2*pi by ring, Real.sin_add_two_pi,
    Real.sin_pi_div_two_sub] at h
  have hv := violation hn' hx
  exact neg_of_mul_neg_right (by linarith only [h, hv] :
    2 * n * sin x ^ 2 * (1 + B0fun n (2*x)) < 0) (by positivity)

theorem no_two (n : ℕ) [NeZero n] (hn : 7 ≤ n) : ¬ TwoQueryCondition n :=
  fun h => (witness n hn).not_ge (h _)

/-- The angular condition holds precisely for the first six positive sizes. -/
theorem condition_iff (n : ℕ) [NeZero n] :
    TwoQueryCondition n ↔ n ≤ 6 := by
  refine ⟨fun h => ?_, fun h => (Circle.two_condition n).mp (Certificate.small h)⟩
  by_contra! hn
  exact no_two _ hn h

/-- Sharp feasibility result for the translation-invariant Laurent program. -/
theorem cutoff (n : ℕ) [NeZero n] : exactTIProgram n 2 ↔ n ≤ 6 :=
  (Circle.two_condition n).trans (condition_iff n)

end Qatlib.Papers.OrderedInsert99.MainResults.Obstruction
