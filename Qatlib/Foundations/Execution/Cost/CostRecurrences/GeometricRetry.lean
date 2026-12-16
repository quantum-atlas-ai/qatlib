/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Geometric retries, failures and expected attempts

The declaration namespace is preserved for existing imports.
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

namespace Qatlib.Papers.AdiabaticQLS23.MainResults

noncomputable section

open scoped BigOperators

/-- The geometric mass `(1 - r) * r ^ n` for `n` failures before success. -/
def retryMass (r : ℝ) (n : ℕ) : ℝ := (1 - r) * r ^ n

/-- The geometric retry mass is nonnegative for `r ∈ [0, 1]`. -/
theorem retryMass_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) :
    0 ≤ retryMass r n := by
  unfold retryMass
  exact mul_nonneg (sub_nonneg.mpr h1) (pow_nonneg h0 n)

/-- For `r ∈ [0, 1)`, the geometric retry masses sum to one. -/
theorem hasSum_retryMass {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => retryMass r n) 1 := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - r)
  have hne : (1 - r) ≠ 0 := by linarith
  simpa [retryMass, hne] using h

/-- The probability mass function of the number of failures before success, with mass `(1 - r) *
r ^ n`. -/
noncomputable abbrev retryPMF (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (retryMass r n), by
    have hnn : HasSum (fun n : ℕ => Real.toNNReal (retryMass r n)) (1 : NNReal) := by
      simpa using (hasSum_retryMass h0 h1).toNNReal (fun n => retryMass_nonneg h0 h1.le n)
    simpa [ENNReal.ofReal] using ENNReal.hasSum_coe.mpr hnn⟩

/-- The real value of `retryPMF` at `n` equals `retryMass r n`. -/
theorem retryPMF_apply {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    (retryPMF r h0 h1 n).toReal = retryMass r n := by
  have h : retryPMF r h0 h1 n = ENNReal.ofReal (retryMass r n) := rfl
  rw [h, ENNReal.toReal_ofReal (retryMass_nonneg h0 h1.le n)]

/-- For `|r| < 1`, the weighted geometric series `∑ (n + 1) * r ^ n` sums to `1 / (1 - r) ^ 2`. -/
theorem hasSum_weighted_repetitions {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) * r ^ n) (1 / (1 - r) ^ 2) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (k := 1) (𝕜 := ℝ) (by simpa using hr)
  simpa [Nat.choose_one_right] using h

/-- The geometric expectation of the number of attempts, counting the final successful attempt. -/
def expectedAttempts (r : ℝ) : ℝ := ∑' n : ℕ, (n + 1 : ℝ) * retryMass r n

/-- The geometric expectation of the number of failures before success. -/
def expectedFailures (r : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) * retryMass r n

/-- For `r ∈ [0, 1)`, the expected number of attempts is `1 / (1 - r)`. See [CostaEtAl2025]. -/
theorem expectedAttempts_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    expectedAttempts r = 1 / (1 - r) := by
  unfold expectedAttempts
  have h := (hasSum_weighted_repetitions (r := r)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1)).mul_left (1 - r)
  have h' : HasSum (fun n : ℕ => (n + 1 : ℝ) * retryMass r n)
      ((1 - r) * (1 / (1 - r) ^ 2)) := by
    convert! h using 1
    ext n
    simp [retryMass, mul_comm, mul_left_comm, mul_assoc]
  rw [h'.tsum_eq]
  have hne : (1 - r) ≠ 0 := by linarith
  field_simp

/-- For `r ∈ [0, 1)`, the expected number of failures is `r / (1 - r)`. See [CostaEtAl2025]. -/
theorem expectedFailures_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    expectedFailures r = r / (1 - r) := by
  unfold expectedFailures
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := r) (by
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1)).mul_left (1 - r)
  have h' : HasSum (fun n : ℕ => (n : ℝ) * retryMass r n)
      ((1 - r) * (r / (1 - r) ^ 2)) := by
    convert! h using 1
    ext n
    simp [retryMass, mul_comm, mul_left_comm, mul_assoc]
  rw [h'.tsum_eq]
  have hne : (1 - r) ≠ 0 := by linarith
  field_simp

/-- For `r ∈ [0, 1)`, the expected number of failures is one less than the expected number of
attempts. -/
theorem expectedFailures_eq_expectedAttempts_sub_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    expectedFailures r = expectedAttempts r - 1 := by
  rw [expectedFailures_eq h0 h1, expectedAttempts_eq h0 h1]
  have hne : (1 - r) ≠ 0 := by linarith
  field_simp
  ring

end

end Qatlib.Papers.AdiabaticQLS23.MainResults
