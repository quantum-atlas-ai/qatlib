/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CommonRegister
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong convergence of the prepared states with a growing record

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

/-- Squared coordinate distance between the finite and limiting vectors. -/
def defect [Fintype C] [DecidableEq C] (R : Record q C) (M : I → Bool)
    (ψ : QState I) (j : ℕ) : ℝ := total (embed R M ψ j - limit M ψ j)

/-- A terminal live part and a missing tail of equal norm account for
the entire discrepancy, with no loss from complex interference. -/
theorem distance_series [Fintype C] [DecidableEq C] (R : Record q C)
    (h : Normalized ψ) (hc : gain M ψ ^ 2 < 1) :
    HasSum (defect R M ψ) (2 * total (live M ψ q)) := by
  have hz : (∑ j ∈ Finset.range q, defect R M ψ (j+1)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [defect,retained R M ψ (Finset.mem_range.mp hj),total]
  have h0 : defect R M ψ 0 = total (live M ψ q) := by
    simp [defect,embed,remaining,limit]
  have ht : (fun n => defect R M ψ (n+(q+1))) = fun n => total (halt M ψ (n+q)) := by
    funext n
    rw [← add_assoc,defect,future,limit,zero_sub]
    simp [total]
  rw [← hasSum_nat_add_iff' (q+1),Finset.sum_range_succ',hz,zero_add,h0,ht,
    show 2 * total (live M ψ q) - total (live M ψ q) = total (live M ψ q) by ring]
  exact unseen h hc q

/-- Squared ℓ² distance, with summability certified above. -/
def distanceSq [Fintype C] [DecidableEq C] (R : Record q C) (M : I → Bool) (ψ : QState I) :=
  ∑' j, defect R M ψ j

/-- The q-flag implementation converges in norm in the common coordinates.
The underlying unitaries need not be the same at different budgets. -/
theorem strong (h : Normalized ψ) (hc : gain M ψ ^ 2 < 1) :
    Tendsto (fun q => Real.sqrt (distanceSq (flags q) M ψ)) atTop (𝓝 0) := by
  have hh : ∀ q, distanceSq (flags q) M ψ = 2 * total (live M ψ q) :=
    fun q => (distance_series (flags q) h hc).tsum_eq
  simp only [hh]
  simpa using ((vanishes h hc).const_mul 2).sqrt

/-- Exact convergence rate for the balanced circuit on the original data. -/
theorem rate (h : Normalized ψ) (hf : 0 < mass M true ψ) (q : ℕ) :
    distanceSq (flags (q+1)) (select M) (joint (coin (1/2)) ψ) =
      (1 + mass M false ψ) * (mass M false ψ ^ 2)^q := by
  rw [distanceSq,(distance_series _ (normalized half_coin.1 h) (contracts h hf)).tsum_eq,
    no_exit M h]
  ring

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
