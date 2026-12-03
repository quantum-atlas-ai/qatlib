/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ManyBodyLearn21.GroundLearning.ShadowMomentBounds

@[expose] public section

/-!
# Empirical tensor Pauli shadow trace-norm event

The event inclusion is applied to actual Born records and the unmodified
arithmetic average from [ManyBodyLearn21], Appendix A.
-/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.ManyBodyLearn21

open Qatlib.Papers.ManyBodyLearn21.GroundLearning
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Classical

/-- The threshold transfer applies to the ordinary arithmetic average of
independent tensor Pauli Born snapshots on a finite system. -/
theorem empirical_trace_failure_bound (n T : ℕ) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) (ε : ℝ) :
    let law := tensorPauliLaw n ρ hρ
    let E (o : Fin (T+1) → Fin n → Fin 3 × Bool) :=
      (((T+1 : ℕ) : ℂ)⁻¹ • ∑ t, tensorPauliSnapshot n (o t)) - ρ
    (∑ o ∈ Finset.univ.filter (fun o => ε ≤ (E o).traceNorm), law.probOf o) ≤
      ∑ o ∈ Finset.univ.filter (fun o => ε / ((2^n : ℕ) : ℝ) ≤ ‖E o‖), law.probOf o := by
  dsimp only
  apply trace_failure_mass_le_operator (Nat.two_pow_pos n)
  intro o
  exact Finset.prod_nonneg (fun t _ => (tensorPauliLaw n ρ hρ).nonneg (o t))

end QatlibTests.ManyBodyLearn21
