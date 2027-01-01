/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.StoppingLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Putting all finite budgets in a common history space

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I C : Type} {q n : ℕ}

namespace Deferred

open Filter Topology
variable [Fintype I] [DecidableEq I] {ψ : QState I} {M : I → Bool}

/-- Amplitudes read in fixed coordinates. Zero means still active. A positive
index is the query at which the first positive flag was written. -/
def embed (R : Record q C) [Fintype C] [DecidableEq C] (M : I → Bool) (ψ : QState I) :
    ℕ → QState I
  | 0 => branch R M ψ R.start
  | j+1 => if h : j < q then branch R M ψ (R.hit ⟨j,h⟩) else 0

/-- The terminal target supported by the recorded stopping vectors. -/
def limit (M : I → Bool) (ψ : QState I) : ℕ → QState I
  | 0 => 0
  | j+1 => halt M ψ j

/-- Unit mass of the limiting vector in the countable orthogonal sum. -/
theorem unit_limit (h : Normalized ψ) (hc : gain M ψ ^ 2 < 1) :
    HasSum (fun i => total (limit M ψ i)) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [limit,total] using first_distribution h hc

/-- Every amplitude in that unit vector lies on marked data. -/
theorem limiting_target (M : I → Bool) (ψ : QState I) (i : I) (hi : M i = false)
    (n : ℕ) : limit M ψ n i = 0 := by
  cases n with
  | zero => rfl
  | succ j => exact halt_support M ψ j i hi

variable [Fintype C] [DecidableEq C]

/-- For an already recorded step the finite and infinite vectors coincide exactly. -/
theorem retained (R : Record q C) (M : I → Bool) (ψ : QState I) {j : ℕ} (hj : j < q) :
    embed R M ψ (j+1) = limit M ψ (j+1) := by
  rw [embed,dite_eq_left hj,recorded,limit]

/-- The as-yet unassigned tail has zero amplitude in the finite circuit. -/
theorem future (R : Record q C) (M : I → Bool) (ψ : QState I) (j : ℕ) :
    embed R M ψ (j+q+1) = 0 := by
  simp [embed,show ¬ j+q < q by omega]

/-- No mass is lost by changing labels in the q-step circuit. -/
theorem unit_embedding (R : Record q C) (M : I → Bool) (h : Normalized ψ) :
    (∑ i ∈ Finset.range (q+1), total (embed R M ψ i)) = 1 := by
  rw [Finset.sum_range_succ',embed,remaining]
  rw [← exhaustive M h q]
  refine congrArg (· + total (live M ψ q)) (Finset.sum_congr rfl fun j hj => ?_)
  rw [retained R _ _ (Finset.mem_range.mp hj)]
  rfl

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
