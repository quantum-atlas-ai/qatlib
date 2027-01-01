/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.StoppedCost

@[expose] public section

/-!
# Uniform asymptotics of the actual query counts

These family forms of [HoyerMoscaDeWolf2003, p. 7] allow varying
input domains, register spaces and checker families. Even the unknown
solution count may vary with the instance.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

variable {X I W : ℕ → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
  [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
  (V : ∀ k, Verifier (X k) (I k) (W k)) (i₀ : ∀ k, I k)

/-- The worst-case query counts of the fixed search family are O(√n).
The estimator is the circuit's count including every verification. -/
theorem search_bigO :
    Asymptotics.IsBigO Filter.atTop (fun k => ((search (V k) (i₀ k)).calls : ℝ))
      (fun k => Real.sqrt (Fintype.card (I k))) := by
  refine Asymptotics.IsBigO.of_bound budget (Filter.Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact search_calls _ _

/-- Under the pointwise checker promise and positivity of t, the expected
query counts of the stopped search family are O(√(n/t)), uniformly in t. -/
theorem adaptive_bigO (x : ∀ k, X k) (f : ∀ k, I k → Bool)
    (h : ∀ k, (V k).Reliable (x k) (f k)) (ht : ∀ k, 0 < count (f k)) :
    Asymptotics.IsBigO Filter.atTop (fun k => (adaptive (V k) (i₀ k)).expected (x k))
      (fun k => Real.sqrt ((Fintype.card (I k) : ℝ) / count (f k))) := by
  refine Asymptotics.IsBigO.of_bound (3 * budget) (Filter.Eventually.of_forall fun k => ?_)
  have hp : 0 ≤ (adaptive (V k) (i₀ k)).expected (x k) :=
    tsum_nonneg (payment_nonneg (V k) (i₀ k) (x k))
  rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (adaptive_expected (i₀ k) (h k) (ht k)).2

end Qatlib.Papers.BndErrSearch03.MainResults.Search
