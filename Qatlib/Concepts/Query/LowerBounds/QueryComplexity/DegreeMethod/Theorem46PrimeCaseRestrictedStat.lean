/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.AdaptiveQueryPurification

@[expose] public section

/-!
# Statement of the prime-case exact query bound

This module defines `Theorem46PrimeCaseRestricted`, a lower-bound proposition for exact
observed-circuit computation of nonconstant symmetric Boolean functions. Under positive input
length and primality of the input length plus one, it requires the input length to be at most
twice the circuit's observed query depth, matching the prime case in [BealsEtAl2001].

## Main definitions

* `Theorem46PrimeCaseRestricted`: the exact query lower-bound statement, with well-formedness,
  normalization, symmetry, and exact acceptance hypotheses.

## References

* [Beals et al., 2001, Corollary 4.7][BealsEtAl2001]
-/

set_option autoImplicit false

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.AdversarySearch

namespace Qatlib.Concepts.QueryComplexity.DegreeMethod

open Qatlib

/-- The assertion that exact computation of a nonconstant symmetric Boolean function by a
well-formed observed circuit requires `n ≤ 2 * observedQueryDepth P` when `n > 0` and `n +
1` is prime, as in [Beals et al., Corollary 4.7][BealsEtAl2001]. -/
def Theorem46PrimeCaseRestricted : Prop :=
  ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
    (P : ObservedCircuit ((Fin n × Bool) × W)) (ψ : QState ((Fin n × Bool) × W))
    (f : (Fin n → Bool) → Bool),
    0 < n →
    observedWellFormed P →
    Normalized ψ →
    (∀ x y : Fin n → Bool,
        (Finset.univ.filter (fun i => x i = true)).card =
          (Finset.univ.filter (fun i => y i = true)).card → f x = f y) →
    (∃ x y : Fin n → Bool, f x ≠ f y) →
    Nat.Prime (n + 1) →
    (∀ g : Fin n → Bool,
        observedAcceptance (workspaceBitOracle (W := W) g) P ψ =
          if f g = true then (1 : ℝ) else 0) →
    n ≤ 2 * observedQueryDepth P

end Qatlib.Concepts.QueryComplexity.DegreeMethod
