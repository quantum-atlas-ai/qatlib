/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Amplitudes
public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Dense
public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Supremum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counterexample to attainment in Eq. (43)

On a single edge together with one isolated vertex, the depth-one
optimum is a strict supremum. This computation starts from the
legal-register Born law and sums over all six possible strings.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent.OneEdge

open Real

/-- The physical expectation in Eq. (42) has two incommensurate frequencies. -/
theorem mean_formula (b : Fin 1 → ℝ) (γ : Fin 0 → ℝ) :
    mean graph b γ = sin (b 0)^2 + sin (√2 * b 0)^2 := by
  change ∑ x, probability graph b γ x * cost graph x = _
  rw [sum_legal]
  simp only [Fintype.sum_bool,Fintype.sum_option,probability_label,cost_label]
  norm_num [cos_sq']
  ring

/-- Every depth-one circuit attains a score strictly below the
combinatorial optimum. -/
theorem mean_lt (b : Fin 1 → ℝ) (γ : Fin 0 → ℝ) : mean graph b γ < 2 := by
  rw [mean_formula]
  exact twoFrequencies_lt (b 0)

/-- The actual one-layer parameter space gives exactly the range of
the two-frequency function, since there are no phase gates at p = 1. -/
theorem values_eq : values graph 0 = Set.range twoFrequencies := by
  ext v
  constructor
  · rintro ⟨b,γ,_,rfl⟩
    exact ⟨b 0,(mean_formula b γ).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨fun _ => t,Fin.elim0,fun i => Fin.elim0 i,mean_formula _ _⟩

/-- Equation (43) fails to define an attained maximum even for
three vertices and one walk. The supremum still equals the optimum. -/
theorem no_maximum :
    IsGreatest (Set.range (cost graph)) 2 ∧ best graph 0 = 2 ∧
      ¬ ∃ m, IsGreatest (values graph 0) m := by
  rw [best,values_eq]
  refine ⟨optimum,twoFrequencies_sup.1,?_⟩
  rintro ⟨m,hm⟩
  obtain ⟨b,rfl⟩ := hm.1
  exact (twoFrequencies_lt b).not_ge (twoFrequencies_lub.2 hm.2)

/-- Deeper circuits can pad this one-walk family, so the supremum
is already the combinatorial optimum at every positive depth. -/
theorem best_all (n : ℕ) : best graph n = 2 := by
  refine le_antisymm (best_le graph n fun x => optimum.2 (Set.mem_range_self x)) ?_
  exact no_maximum.2.1.ge.trans (best_monotone graph (Nat.zero_le n))

end Qatlib.Papers.QAOAOrig14.MainResults.Independent.OneEdge
