/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DeferredLaw
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.VerifiedAnswer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The infinite stopping law and its exact unobserved tail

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

/-- The mass still evolving tends to zero under a strict contraction of
the rejected component. This includes an immediate zero gain. -/
theorem vanishes (h : Normalized ψ) (hc : gain M ψ ^ 2 < 1) :
    Tendsto (fun n => total (live M ψ n)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [survival M h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hc).const_mul
    (mass M false ψ)

/-- The first-positive probabilities constitute a probability distribution
on the natural numbers. No missing mass remains at infinity. -/
theorem first_distribution (h : Normalized ψ) (hc : gain M ψ ^ 2 < 1) :
    HasSum (fun j => total (halt M ψ j)) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun j => Finset.sum_nonneg fun i _ => sq_nonneg ‖halt M ψ j i‖) 1).mpr
  have he : ∀ q, exits M ψ q = 1 - total (live M ψ q) :=
    fun q => eq_sub_of_add_eq (exhaustive M h q)
  change Tendsto (exits M ψ) atTop _
  rw [funext he]
  simpa using (vanishes h hc).const_sub (1:ℝ)

/-- The squared norm of every omitted tail is exactly the live mass. -/
theorem unseen (h : Normalized ψ) (hc : gain M ψ ^ 2 < 1) (q : ℕ) :
    HasSum (fun j => total (halt M ψ (j+q))) (total (live M ψ q)) := by
  have ht := (hasSum_nat_add_iff' q).mpr (first_distribution h hc)
  have he : 1 - exits M ψ q = total (live M ψ q) := by linarith only [exhaustive M h q]
  rw [← he]
  exact ht

omit [DecidableEq I] in
/-- For the balanced input any nonzero initial target amplitude suffices. -/
theorem contracts (h : Normalized ψ) (hf : 0 < mass M true ψ) :
    gain (select M) (joint (coin (1/2)) ψ) ^ 2 < 1 := by
  rw [half_gain M h]
  have hp := mass_nonneg M false ψ
  rw [complement M h] at hf
  nlinarith only [hp,hf]

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
