/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.HarmonicWeights
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The constant term in the Høyer–Neerbek–Shi comparison

[ChildsLee2008], §5.3, p. 10, gives the additive constant in the harmonic
objective. Both the logarithm of the actual half-size and the harmonic
number minus Euler's constant lie between two consecutive logarithms.
This keeps the inverse-size error uniform across the two parities.
-/

public section
set_option autoImplicit false
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound
open scoped Asymptotics

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- At every size at least two, the explicit error of the harmonic objective
with constant term (2/π)(γ−log 2) is bounded by 6/(πn). -/
theorem harmonic_objective_log_error {n : ℕ} (hn : 2 ≤ n) :
    |objective n (harmonicWeight n) - (2 / Real.pi) *
      (Real.log n + Real.eulerMascheroniConstant - Real.log 2)| ≤
        (6 / Real.pi) * (n : ℝ)⁻¹ := by
  let m := n/2
  have hm : 0 < m := by dsimp [m]; omega
  have hr : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hleft := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have hright := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  unfold Real.eulerMascheroniSeq at hleft
  rw [Real.eulerMascheroniSeq', ite_eq_right hm.ne'] at hright
  have hml : (m : ℝ) ≤ (n : ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast (show m*2 ≤ n by dsimp [m]; omega)
  have hmh : (n : ℝ)/2 ≤ m+1 := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast (show n ≤ (m+1)*2 by dsimp [m]; omega)
  have hlogl := Real.log_le_log hr hml
  have hlogh := Real.log_le_log (by positivity : 0 < (n : ℝ)/2) hmh
  have hdiff : Real.log ((m : ℝ)+1) - Real.log m ≤ (m : ℝ)⁻¹ := by
    rw [← Real.log_div (by positivity) hr.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  have hsum : |(harmonic m : ℝ) - (Real.log ((n : ℝ)/2) + Real.eulerMascheroniConstant)| ≤
      (m : ℝ)⁻¹ := by
    rw [abs_le]
    constructor <;> linarith only [hleft,hright,hlogl,hlogh,hdiff]
  have hsize : (m : ℝ)⁻¹ ≤ 3 * (n : ℝ)⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ hr hn').mpr
    have : (n : ℝ) ≤ 3*(m : ℝ) := by exact_mod_cast (show n ≤ 3*m by dsimp [m]; omega)
    linarith
  have value : objective n (harmonicWeight n) = (2 / Real.pi) * (harmonic m : ℝ) := by
    rw [harmonic_weight_objective n (by omega)]
    simp [harmonic, m, one_div]
  rw [value, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  rw [Real.log_div hn'.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hsum
  have hterm : Real.log n + Real.eulerMascheroniConstant - Real.log 2 =
      (Real.log n - Real.log 2) + Real.eulerMascheroniConstant := by ring
  rw [hterm]
  calc
    _ ≤ (2 / Real.pi) * (3 * (n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (hsum.trans hsize) (by positivity)
    _ = _ := by ring

/-- The finite harmonic benchmark has the complete expansion from p. 10,
including the constant γ−log 2 and an O(1/n) remainder. -/
theorem harmonic_objective_log_is_big_o :
    (fun n : ℕ => objective n (harmonicWeight n) - (2 / Real.pi) *
      (Real.log n + Real.eulerMascheroniConstant - Real.log 2)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ)⁻¹) := by
  apply Asymptotics.IsBigO.of_bound (6 / Real.pi)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    using harmonic_objective_log_error hn

end Qatlib.Papers.AdversarySrch07.AdversarySdp
