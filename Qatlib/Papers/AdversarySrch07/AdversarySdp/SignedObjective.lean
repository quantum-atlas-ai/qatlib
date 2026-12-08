/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.DoublingEstimate
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.SignedWitness

@[expose] public section

/-!
# A uniform finite-size bound for signed ordered-search weights

The Section 6 construction in [ChildsLee2008] bounds (P±) by one plus the
nonnegative optimum at twice the size. A finite tail estimate gives an explicit
constant relative to the nonnegative optimum at the original size.
-/

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator BigOperators
open Filter Asymptotics
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- Every signed feasible objective in (P±) is at most three above the attainable
optimum of (P) at the same positive size. -/
theorem signed_objective_le_nonnegative_add_three {n : ℕ} (hn : 0 < n) (γ : ℕ → ℝ)
    (hγ : ‖toeplitz n γ‖ ≤ 1) :
    IsGreatest (primalValues n) (explicitPositiveValue n) ∧
      objective n γ ≤ explicitPositiveValue n + 3 := by
  refine ⟨(optimal_value_explicit n hn).1, ?_⟩
  linarith [signed_objective_le_doubled_sum hn γ hγ, twice_xi_sum_le_explicit_positive_value_add_two n]

/-- The supremum of the objective over the size-`n` signed program (P±) on p. 5. -/
noncomputable def signedProgramValue (n : ℕ) : ℝ :=
  sSup {z | ∃ γ : ℕ → ℝ, ‖toeplitz n γ‖ ≤ 1 ∧ objective n γ = z}

private theorem nonnegative_witness_signed {n : ℕ} (hn : 0 < n) :
    ∃ γ : ℕ → ℝ, ‖toeplitz n γ‖ ≤ 1 ∧ objective n γ = explicitPositiveValue n := by
  obtain ⟨γ, hp, he⟩ := (optimal_value_explicit n hn).1.1
  exact ⟨γ, hp.2, he⟩

/-- Allowing signed weights increases the optimum by at most three at any positive size. -/
theorem signed_program_gap_bounds {n : ℕ} (hn : 0 < n) :
    0 ≤ signedProgramValue n - explicitPositiveValue n ∧
      signedProgramValue n - explicitPositiveValue n ≤ 3 := by
  let vals : Set ℝ := {z | ∃ γ : ℕ → ℝ, ‖toeplitz n γ‖ ≤ 1 ∧ objective n γ = z}
  have hmem : explicitPositiveValue n ∈ vals := nonnegative_witness_signed hn
  have hb : ∀ z ∈ vals, z ≤ explicitPositiveValue n + 3 := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact (signed_objective_le_nonnegative_add_three hn γ hγ).2
  have lo := le_csSup (show BddAbove vals from ⟨_, hb⟩) hmem
  have hi := csSup_le (show vals.Nonempty from ⟨_, hmem⟩) hb
  change 0 ≤ sSup vals - explicitPositiveValue n ∧ sSup vals - explicitPositiveValue n ≤ 3
  exact ⟨sub_nonneg.mpr lo, by linarith⟩

/-- The signed and nonnegative values of the concrete Toeplitz programs differ by a
bounded amount as the input size grows. -/
theorem signed_program_gap_is_big_o :
    (fun n : ℕ => signedProgramValue n - explicitPositiveValue n) =O[atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 3
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h := signed_program_gap_bounds (n := n) (by omega)
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1, abs_one, mul_one] using h.2

/-- At sizes at least two, the p. 12 upper correction is explicit: its remainder
above `1 + (2/π) log 2` is at most `9/n`. -/
theorem signed_program_gap_le_log_two {n : ℕ} (hn : 2 ≤ n) :
    signedProgramValue n - explicitPositiveValue n ≤ 1 + 2 / Real.pi * Real.log 2 + 9 / n := by
  have pos : 0 < n := by omega
  have doubled := (abs_le.mp (double_difference_estimate n hn)).2
  change sSup _ - explicitPositiveValue n ≤ _
  apply sub_le_iff_le_add.mpr
  apply csSup_le ⟨explicitPositiveValue n, nonnegative_witness_signed pos⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have h := signed_objective_le_doubled_sum pos γ hγ
  rw [← explicit_positive_value_even] at h
  linarith

end Qatlib.Papers.AdversarySrch07.AdversarySdp
