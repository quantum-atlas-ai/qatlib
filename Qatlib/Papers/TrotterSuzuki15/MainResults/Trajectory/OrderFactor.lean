/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Optimization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform integer bounds and the missing exponential coefficient
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open SourceTermCount

/-- The common cost factor for the two oscillator applications. -/
def orderFactor (p : ℕ) (R : ℝ) := (5:ℝ)^(2*p) * R^(1/(2*(p:ℝ)))

/-- The exact logarithmic objective of the scalar factor. -/
theorem factor_eq_exp (p : ℕ) {R : ℝ} (hR : 0 < R) :
    orderFactor p R = Real.exp (logFactor p (Real.log R)) := by
  rw [orderFactor,← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5),
    Real.rpow_def_of_pos hR,← Real.exp_add]
  unfold logFactor
  congr 1
  push_cast
  ring

/-- At all integer orders the corrected continuous optimum lower
bounds the expression appearing in the complexity estimate. -/
theorem integer_lower {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 1 ≤ R) :
    Real.exp (2 * Real.sqrt (Real.log R * Real.log 5)) ≤ orderFactor p R := by
  rw [factor_eq_exp p (by linarith),Real.exp_le_exp]
  exact factor_lower (by positivity) (Real.log_nonneg hR)

/-- Rounding the continuous choice costs at most the absolute
factor 25, uniformly in R. -/
theorem integer_upper {R : ℝ} (hR : 1 ≤ R) :
    orderFactor (max 1 (Nat.ceil (best (Real.log R)))) R ≤
      25 * Real.exp (2 * Real.sqrt (Real.log R * Real.log 5)) := by
  have he : Real.exp (2*Real.log 5) = 25 := by
    rw [two_mul,Real.exp_add,Real.exp_log (by norm_num)]
    norm_num
  rw [factor_eq_exp _ (by linarith)]
  refine (Real.exp_le_exp.mpr (rounded_upper (Real.log_nonneg hR))).trans_eq ?_
  rw [Real.exp_add,he,mul_comm]

/-- The first factorization keeps t outside and the entire
dimension-time ratio inside the logarithmic balance. -/
theorem shape_eq (p : ℕ) {M t ε : ℝ} (hm : 0 ≤ M) (ht : 0 < t) (hε : 0 < ε) :
    Fock.shape p M t ε = t * orderFactor p (M*t/ε) := by
  rw [Fock.shape,orderFactor,Real.rpow_add ht,Real.rpow_one,
    show M*t/ε = M/ε*t by ring,Real.mul_rpow (by positivity) ht.le]
  ring

/-- Even the optimal real choice has a larger exponential
coefficient than the one printed after Eq. (15). -/
theorem exponent_lower {R : ℝ} (hR : 1 ≤ R) :
    2 * Real.sqrt (Real.log R) ≤ 2 * Real.sqrt (Real.log R * Real.log 5) := by
  have h5 : 1 ≤ Real.log 5 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (by linarith [Real.exp_one_lt_d9])
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (le_mul_of_one_le_right (Real.log_nonneg hR) h5)) (by norm_num)

/-- No constant outside the exponential can absorb the missing
coefficient in the order-dependent factor, even for variable
integer choices of p. -/
theorem factor_obstruction (C : ℝ) :
    ∀ᶠ R : ℝ in Filter.atTop, ∀ p : ℕ, 0 < p →
      C * Real.exp (Real.sqrt (Real.log R)) < orderFactor p R := by
  have ht := Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [ht.eventually (Filter.eventually_gt_atTop C),Filter.eventually_ge_atTop 1]
    with R hC hR p hp
  calc
    _ < Real.exp (Real.sqrt (Real.log R)) * Real.exp (Real.sqrt (Real.log R)) :=
      mul_lt_mul_of_pos_right hC (Real.exp_pos _)
    _ = Real.exp (2 * Real.sqrt (Real.log R)) := by rw [two_mul,Real.exp_add]
    _ ≤ _ := (Real.exp_le_exp.mpr (exponent_lower hR)).trans (integer_lower hp hR)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
