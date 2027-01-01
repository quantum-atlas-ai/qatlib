/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CachedSolutions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coefficient sizes and the number of cached terms

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QAlgorithms97.MainResults.OracleInterfaces
variable {n m b : ℕ}


namespace Queries

open Theorem2

variable {p : Fin m → Finset (Fin n) → Bool}
  {t : List (Finset (Fin n) × ℤ)}

/-- A single local difference uses at most eight table entries.
This counts terms in the signed sum, with no oracle calls. -/
theorem at_most_eight {S : Finset (Fin n)} (h : S.card ≤ 3) :
    S.powerset.card ≤ 8 := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h

/-- The signed sum is bounded independently of the size of the ambient cube. -/
theorem coefficient_bound (p : Fin m → Finset (Fin n) → Bool)
    {S : Finset (Fin n)} (h : S.card ≤ 3) :
    |mobius (violations p) S| ≤ 8*(m:ℤ) := by
  rw [mobius]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S.powerset, (m:ℤ) := by
      apply Finset.sum_le_sum
      intro I _
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (size_bound p I).1]
      exact (size_bound p I).2
    _ = S.powerset.card * (m:ℤ) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast at_most_eight h) (by positivity)

/-- The bound applies to the coefficients obtained from actual measured data. -/
theorem signed_cache (p : Fin m → Finset (Fin n) → Bool)
    (ht : Possible (outputOracle (bits p)) (schedule n) t) (I : Finset (Fin n)) (h : I.card ≤ 3) :
    |mobius (entry t) I| ≤ 8*(m:ℤ) := by
  rw [(unique_log p _ _).mp ht,coefficient _ h]
  exact coefficient_bound p h

/-- The total number of signed table summands used to prepare all
coefficients is at most eight times the number of queries. -/
theorem cached_terms (n : ℕ) :
    (∑ S ∈ lowWeightAssignments n, S.powerset.card) ≤
      8*(1+n+n.choose 2+n.choose 3) := by
  calc
    _ ≤ ∑ _ ∈ lowWeightAssignments n, 8 :=
      Finset.sum_le_sum fun S h => at_most_eight
        ((Finset.mem_filter.mp h).2)
    _ = _ := by rw [Finset.sum_const,card_lowWeightAssignments,smul_eq_mul,mul_comm]

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
