/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A diagonal test multiplier for Fourier differences

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.BornBridge

/-- Weight a complex vector by a real function on frequencies. -/
def weighted (f : V n d → ℝ) (v : QState (V n d)) : QState (V n d) :=
  fun m => (f m:ℂ) * v m

/-- Apply the multiplier to the Fourier coordinates of an arbitrary
normalized state. -/
theorem weighted_bound (w : V n d) {f : V n d → ℝ} {M : ℝ}
    (hf : ∀ m, |f m| ≤ M) (hm : 0 ≤ M)
    {v : QState (V n d)} (hv : Normalized v) :
    ‖toEuclidean_fromVec (weighted f (aligned w v))‖ ≤ M := by
  apply le_of_sq_le_sq _ hm
  rw [norm_toEuclidean_fromVec_sq]
  calc
    _ ≤ ∑ m, M^2 * mag v m ^ 2 := by
      refine sum_le_sum fun m _ => ?_
      rw [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,aligned_norm,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf m) 2)
        (sq_nonneg _)
    _ = _ := by rw [← mul_sum,mag_parseval hv,mul_one]

/-- Test vector with one copy of the zero-mode coordinate per
frequency, weighted by f. -/
def copies (w : V n d) (f : V n d → ℝ) (v : QState (V n d)) : QState (V n d) :=
  fun m => (f m:ℂ) * aligned w v 0

/-- Norm of the complete vector of copies. -/
theorem copies_norm (w : V n d) (f : V n d → ℝ) (v : QState (V n d)) :
    ‖toEuclidean_fromVec (copies w f v)‖ = Real.sqrt (∑ m, f m ^ 2) * mag v 0 := by
  have hm : 0 ≤ mag v 0 := norm_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_toEuclidean_fromVec_sq,mul_pow,Real.sq_sqrt
    (sum_nonneg fun _ _ => sq_nonneg _),sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [copies,norm_mul,Complex.norm_real,Real.norm_eq_abs,aligned_norm,mul_pow,sq_abs]

/-- The comparison vector is the difference between the two test
vectors used above. -/
theorem weighted_difference (w : V n d) (f : V n d → ℝ) (v : QState (V n d)) :
    weighted f (difference w v) =
      copies w f v - weighted f (aligned w v) := by
  funext m
  exact mul_sub _ _ _

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
