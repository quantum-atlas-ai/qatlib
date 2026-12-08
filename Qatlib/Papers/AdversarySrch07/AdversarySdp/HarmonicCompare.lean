/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.HarmonicBound
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.DoublingEstimate
import Qatlib.Papers.AdversarySrch07.MainResults.XiSequence.XiBasic
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Strict comparison with the optimal ordered-search adversary

[ChildsLee2008], Theorem 1 and Section 5.1, compare the harmonic construction to
the exact optimum. The first summand already gives strict improvement at every
size at least two. For a singleton the odd formula supplies the middle square.
-/

set_option autoImplicit false

open Qatlib.Papers.AdversarySrch07.MainResults (xi ospAdvNonneg)
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence (xi_zero)
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound (objective)

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- The first term makes the sum of `π ξᵢ²` strictly larger than the positive harmonic sum. -/
private theorem harmonic_lt_pi_xi_sum {m : ℕ} (hm : 0 < m) :
    (harmonic m : ℝ) < Real.pi * ∑ i ∈ Finset.range m, xi i ^ 2 := by
  have hzero : (((0 : ℕ) : ℝ) + 1)⁻¹ < Real.pi * xi 0 ^ 2 := by
    simpa [xi_zero] using (show 1 < Real.pi by linarith [Real.pi_gt_three])
  rw [Finset.mul_sum]
  have h : (∑ i ∈ Finset.range m, ((i : ℝ) + 1)⁻¹) < ∑ i ∈ Finset.range m, Real.pi * xi i ^ 2 := by
    apply Finset.sum_lt_sum
    · intro i _
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact hzero.le
      · exact (pi_mul_xi_sq_bounds i hi).1
    · exact ⟨0, Finset.mem_range.mpr hm, hzero⟩
  simpa [harmonic] using h

/-- The explicit odd and even optima of Theorem 1 strictly exceed the Section 5.1 objective. -/
theorem harmonic_objective_lt_optimum {n : ℕ} (hn : 0 < n) :
    objective n (harmonicWeight n) < explicitPositiveValue n := by
  rw [harmonic_objective_value hn]
  by_cases hm : n / 2 = 0
  · have en : n = 1 := by omega
    subst n
    norm_num [explicitPositiveValue, xi_zero, show Odd 1 from ⟨0,rfl⟩]
  · have hsum := harmonic_lt_pi_xi_sum (Nat.pos_of_ne_zero hm)
    have hdiv : (harmonic (n / 2) : ℝ) / Real.pi < ∑ i ∈ Finset.range (n / 2), xi i ^ 2 :=
      (div_lt_iff₀ Real.pi_pos).mpr (by simpa [mul_comm] using hsum)
    have middle : 0 ≤ (if Odd n then xi (n / 2) ^ 2 else 0) := by split <;> positivity
    unfold explicitPositiveValue
    rw [show (2 / Real.pi) * (harmonic (n / 2) : ℝ) =
      2 * ((harmonic (n / 2) : ℝ) / Real.pi) by ring]
    linarith

/-- On the actual cyclic input family, the optimal nonnegative adversary strictly improves
the harmonic witness for every positive size, including one. -/
theorem harmonic_lt_source_adversary {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal ((2 / Real.pi) * (harmonic (n / 2) : ℝ)) < ospAdvNonneg n := by
  obtain ⟨γ, hγ, hval⟩ := (optimal_value_explicit n hn).1.1
  have h := harmonic_objective_lt_optimum hn
  rw [harmonic_objective_value hn, ← hval] at h
  have hsum : 0 ≤ (harmonic (n / 2) : ℝ) := (log_add_one_le_harmonic _).trans'
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n / 2 + 1 by omega)))
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (by positivity) hsum)).mpr h).trans_le
    (primal_objective_le_osp_adv_nonneg n hn γ hγ)

end Qatlib.Papers.AdversarySrch07.AdversarySdp
