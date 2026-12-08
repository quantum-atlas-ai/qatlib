/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.SourceEquivalence
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.SignedObjective

@[expose] public section

/-!
# The signed adversary advantage for the circular input family

Theorem 1 of [ChildsLee2008] compares the two adversary bounds with the bit masks
of the original cyclic inputs. Combining the witness reduction with the explicit
dual matrices gives bounds on those suprema at every positive size.
-/

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator ENNReal
open Filter Asymptotics
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

private theorem explicit_nonnegative (n : ℕ) : 0 ≤ explicitPositiveValue n := by
  unfold explicitPositiveValue
  split <;> positivity

/-- The nonnegative adversary value on the original masks is the finite closed
Toeplitz optimum at every positive list size. -/
theorem osp_adv_nonneg_eq_explicit {n : ℕ} (hn : 0 < n) :
    ospAdvNonneg n = ENNReal.ofReal (explicitPositiveValue n) := by
  obtain ⟨γ, hγ, he⟩ := (optimal_value_explicit n hn).1.1
  apply le_antisymm
  · rw [osp_adv_nonnegative_eq_primal_sup hn]
    apply iSup_le
    intro a
    exact ENNReal.ofReal_le_ofReal ((optimal_value_explicit n hn).1.2 ⟨a.val, a.property, rfl⟩)
  · rw [← he]
    exact primal_objective_le_osp_adv_nonneg n hn γ hγ

/-- The full signed adversary supremum on the original bit masks equals the finite
signed Toeplitz optimum, including the identity output constraint. -/
theorem osp_adv_neg_eq_signed_program {n : ℕ} (hn : 0 < n) :
    ospAdvNeg n = ENNReal.ofReal (signedProgramValue n) := by
  let vals : Set ℝ := {z | ∃ γ : ℕ → ℝ, ‖toeplitz n γ‖ ≤ 1 ∧ objective n γ = z}
  have bounded : BddAbove vals := by
    refine ⟨explicitPositiveValue n + 3, ?_⟩
    rintro _ ⟨γ,hγ,rfl⟩
    exact (signed_objective_le_nonnegative_add_three hn γ hγ).2
  have upper : ospAdvNeg n ≤ ENNReal.ofReal (signedProgramValue n) := by
    rw [osp_adv_signed_eq_primal_sup hn]
    apply iSup_le
    intro w
    exact ENNReal.ofReal_le_ofReal (le_csSup bounded
      (show objective n w.val ∈ vals from ⟨w.val, w.property, rfl⟩))
  have hf : ospAdvNeg n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
  apply le_antisymm upper
  apply (ENNReal.ofReal_le_iff_le_toReal hf).2
  obtain ⟨γ, hγ, he⟩ := (optimal_value_explicit n hn).1.1
  change sSup vals ≤ (ospAdvNeg n).toReal
  apply csSup_le (show vals.Nonempty from ⟨explicitPositiveValue n, γ, hγ.2, he⟩)
  rintro _ ⟨a,ha,rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hf).1 (signed_primal_objective_le_osp_adv_neg n hn a ha)

/-- At each positive size the signed gain measured on source adversary values is
between zero and three. Both extended-real suprema are finite. -/
theorem osp_signed_gain_bounds {n : ℕ} (hn : 0 < n) :
    ospAdvNonneg n ≠ ⊤ ∧ ospAdvNeg n ≠ ⊤ ∧
    0 ≤ (ospAdvNeg n).toReal - (ospAdvNonneg n).toReal ∧
    (ospAdvNeg n).toReal - (ospAdvNonneg n).toReal ≤ 3 := by
  have h := signed_program_gap_bounds hn
  have hs : 0 ≤ signedProgramValue n := (explicit_nonnegative n).trans (sub_nonneg.mp h.1)
  rw [osp_adv_nonneg_eq_explicit hn, osp_adv_neg_eq_signed_program hn,
    ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal (explicit_nonnegative n)]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, h⟩

/-- Theorem 1's bounded signed gain, stated directly for the original bit-oracle
adversary suprema. -/
theorem osp_signed_gain_is_big_o :
    (fun n : ℕ => (ospAdvNeg n).toReal - (ospAdvNonneg n).toReal) =O[atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 3
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h := (osp_signed_gain_bounds (n := n) (by omega)).2.2
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1, abs_one, mul_one] using h.2

/-- At sizes above one, the finite remainder in the signed source bound above
`1+(2/π)log 2` is at most `9/n`, as in the comparison on p. 12. -/
theorem osp_signed_gain_le_log_two {n : ℕ} (hn : 2 ≤ n) :
    (ospAdvNeg n).toReal - (ospAdvNonneg n).toReal ≤
      1 + 2 / Real.pi * Real.log 2 + 9 / n := by
  have pos : 0 < n := by omega
  have hs := (explicit_nonnegative n).trans (sub_nonneg.mp (signed_program_gap_bounds pos).1)
  rw [osp_adv_nonneg_eq_explicit pos, osp_adv_neg_eq_signed_program pos,
    ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal (explicit_nonnegative n)]
  exact signed_program_gap_le_log_two hn

end Qatlib.Papers.AdversarySrch07.AdversarySdp
