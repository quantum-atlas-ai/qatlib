/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.RandCompile.ChannelBudget.QspSimulation
public import Qatlib.Concepts.Linear.Transforms.QspSimulation.Achievability.CleanSignalSimulation

@[expose] public section

/-!
# An explicit polynomial degree for each RI signal

Use the proved factorial cutoff at twice the signal time. This controls
the Taylor polynomial used by the counted clean-workspace compiler. The
per-collision precision is charged before summing the query counts.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.RandCompile.ChannelBudget

/-- Accuracy before the three levels of coherent amplification. -/
def target (η : ℝ) := min 1 (η ^ 2 / 6750)

/-- The polynomial truncation count selected for the physical pulse. -/
def degree (s η : ℝ) := jaCount (2 * |s|) (target η)

theorem target_pos {η : ℝ} (he : 0 < η) : 0 < target η := by
  unfold target
  positivity

theorem degree_bounds (s : ℝ) {η : ℝ} (he : 0 < η) :
    let n := degree s η
    0 < n ∧ 2 * |s| ≤ (n : ℝ) + 1 ∧
    exponentialTaylorError s n < 1 ∧ exponentialTaylorError s n ≤ η ^ 2 / 6750 ∧
    (n : ℝ) ≤ 11 * jaIdealShape (2 * |s|) (target η) := by
  have hd : JaDomain (2 * |s|) (target η) := ⟨by positivity,target_pos he⟩
  obtain ⟨_,h₁,h₂⟩ := jaCount_near_optimal _ _ hd
  have hn : 2 * |s| + 1 ≤ (degree s η : ℝ) := jaCount_ge_time _ _
  have hp : 0 < (degree s η : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hu : 16 * exponentialTaylorError s (degree s η) ≤ target η := by
    rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow] at h₂
    have h₃ : 4 * (|s| ^ (degree s η) / ((degree s η).factorial : ℝ)) ≤ target η / 8 := by
      refine le_trans (le_of_eq ?_) h₂
      unfold degree
      field_simp
    unfold exponentialTaylorError
    linarith
  refine ⟨by exact_mod_cast hp,by linarith,?_,?_,h₁⟩
  · linarith [show target η ≤ 1 from min_le_left _ _]
  · linarith [show target η ≤ η ^ 2 / 6750 from min_le_right _ _,target_pos he]

private theorem power_tail (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 2 * x ≤ n + 1)
    (j : ℕ) :
    x ^ (j+n) / ((j+n).factorial : ℝ) ≤ x ^ n / (n.factorial : ℝ) * (1/2 : ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hr : x / ((j+n : ℕ) + 1 : ℝ) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [Nat.succ_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ x,
      pow_succ (1/2 : ℝ), ← mul_assoc]
    refine le_trans ?_ (mul_le_mul ih hr (by positivity) (by positivity))
    rw [div_mul_div_comm, mul_comm ((j+n : ℕ).factorial : ℝ)]

/-- Matrix Taylor tail compatible with the scalar phase-synthesis degree. -/
theorem matrix_error {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (s : ℝ)
    (ha : ‖A‖ ≤ 1) {n : ℕ} (hn : 0 < n) (hc : 2 * |s| ≤ (n : ℝ) + 1) :
    ‖Polynomial.aeval A (exponentialTaylorPolynomial s n) -
      hamiltonianEvolution A s‖ ≤ exponentialTaylorError s n := by
  let X := (-Complex.I * (s : ℂ)) • A
  let f (j : ℕ) := (j.factorial : ℂ)⁻¹ • X ^ j
  have hx : ‖X‖ ≤ |s| := by
    unfold X
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ha
  have hf : Summable f := NormedSpace.expSeries_summable' X
  have hs : Summable (fun j => ‖f j‖) := NormedSpace.norm_expSeries_summable' X
  have ht : NormedSpace.exp X - ∑ j ∈ Finset.range n, f j = ∑' j, f (j+n) := by
    have h := hf.sum_add_tsum_nat_add n
    have he : ∑' j, f j = NormedSpace.exp X := (NormedSpace.exp_series_hasSum_exp' X).tsum_eq
    rw [he] at h
    exact (eq_sub_of_add_eq' h).symm
  have hb (j : ℕ) : ‖f (j+n)‖ ≤ |s| ^ n / (n.factorial : ℝ) * (1/2 : ℝ)^j := by
    refine le_trans ?_ (power_tail |s| (abs_nonneg _) n hc j)
    unfold f
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((norm_pow_le' X (by omega : 0 < j+n)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hx _)) (by positivity)
  have htail : Summable fun j => ‖f (j+n)‖ := (summable_nat_add_iff n).2 hs
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_left (|s| ^ n / (n.factorial : ℝ))
  rw [aeval_exponentialTaylorPolynomial,norm_sub_rev]
  change ‖NormedSpace.exp X - ∑ j ∈ Finset.range n, f j‖ ≤ _
  rw [ht]
  refine (norm_tsum_le_tsum_norm htail).trans ((htail.tsum_le_tsum hb hg.summable).trans ?_)
  rw [hg.tsum_eq, exponentialTaylorError]
  exact le_of_eq (by ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
