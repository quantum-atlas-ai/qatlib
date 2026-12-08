/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.PrimalWitness
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.SourceReduction

@[expose] public section

/-!
# Exact adversary values and their Toeplitz programs

[ChildsLee2008], Theorem 1 and §4, pp. 2, 4–5. The real nonnegative and signed
Toeplitz programs have the same suprema as the corresponding adversary witnesses
over the unrestricted complex matrix space with real entries, identity output
labels and all the original circular bit masks.
-/

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator ENNReal
open Qatlib.Concepts.GramQueryCore.LowerBoundTools
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- The entire nonnegative source adversary supremum agrees with the objective of
the best nonnegative Toeplitz weight vectors. -/
theorem osp_adv_nonnegative_eq_primal_sup {n : ℕ} (hn : 0 < n) :
    ospAdvNonneg n = ⨆ γ : {γ : ℕ → ℝ // PrimalFeasible n γ},
      ENNReal.ofReal (objective n γ.val) := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨Γ, hh, hr, hd, hp, hf⟩
    obtain ⟨γ, hγ, hval⟩ := nonnegative_source_to_primal hn Γ hh hr (fun i => hd i i rfl) hp hf
    exact le_iSup_of_le ⟨γ, hγ⟩ (ENNReal.ofReal_le_ofReal hval)
  · apply iSup_le
    intro γ
    exact primal_objective_le_osp_adv_nonneg n hn γ.val γ.property

/-- The signed Toeplitz optimization ranges over all real weights and recovers
the unrestricted signed adversary value of the circular input family. -/
theorem osp_adv_signed_eq_primal_sup {n : ℕ} (hn : 0 < n) :
    ospAdvNeg n = ⨆ γ : {γ : ℕ → ℝ // ‖toeplitz n γ‖ ≤ 1},
      ENNReal.ofReal (objective n γ.val) := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨Γ, hh, hr, hd, hf⟩
    obtain ⟨γ, hγ, hval⟩ := signed_source_to_primal hn Γ hh hr (fun i => hd i i rfl) hf
    exact le_iSup_of_le ⟨γ, hγ⟩ (ENNReal.ofReal_le_ofReal hval.ge)
  · apply iSup_le
    intro γ
    exact signed_primal_objective_le_osp_adv_neg n hn γ.val γ.property

private theorem source_value_of_maximum {n : ℕ} (hn : 0 < n) {z : ℝ}
    (hz : IsGreatest (primalValues n) z) : ospAdvNonneg n = ENNReal.ofReal z := by
  apply le_antisymm
  · rw [osp_adv_nonnegative_eq_primal_sup hn]
    exact iSup_le fun γ => ENNReal.ofReal_le_ofReal (hz.2 ⟨γ.val, γ.property, rfl⟩)
  · obtain ⟨γ, hγ, rfl⟩ := hz.1
    exact primal_objective_le_osp_adv_nonneg n hn γ hγ

/-- The nonnegative adversary optimum for a positive even list size has the exact
central-binomial formula in [ChildsLee2008], Theorem 1. -/
theorem osp_adv_nonnegative_even (m : ℕ) (hm : 0 < m) :
    ospAdvNonneg (2*m) = ENNReal.ofReal (2 * ∑ i ∈ Finset.range m, xi i ^ 2) :=
  source_value_of_maximum (by omega) (optimal_value_even m hm).1

/-- The nonnegative adversary optimum for every odd list size has the additional
middle square in [ChildsLee2008], Theorem 1. -/
theorem osp_adv_nonnegative_odd (m : ℕ) :
    ospAdvNonneg (2*m+1) = ENNReal.ofReal (2 * (∑ i ∈ Finset.range m, xi i ^ 2) + xi m ^ 2) :=
  source_value_of_maximum (by omega) (optimal_value_odd m).1

end Qatlib.Papers.AdversarySrch07.AdversarySdp
