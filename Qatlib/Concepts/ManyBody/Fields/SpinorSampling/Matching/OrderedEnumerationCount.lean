/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Fields.SpinorSampling.Matching.MatchedRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Qatlib.Foundations.PureStateMath

/-!
# Ordered Enumeration Count

Ordered Enumeration Count constructions and identities for Spinor Sampling.
-/

open Qatlib.Concepts.SpinorSampling.Model

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false

namespace Qatlib.Concepts.SpinorSampling.Matching.Matched
noncomputable section

variable {S : Type} [DecidableEq S]

/-- A site set of cardinality `k` has exactly `k!` bijective enumerations indexed by `Fin k`. -/
theorem finset_ordered_enumeration_count (A : Finset S) {k : ℕ}
    (hcard : A.card=k) :
    Fintype.card (Fin k ≃ A)=Nat.factorial k := by
  let e : Fin k ≃ A := (Equiv.cast (congrArg Fin hcard.symm)).trans A.equivFin.symm
  rw [Fintype.card_equiv e, Fintype.card_fin]

end
end Qatlib.Concepts.SpinorSampling.Matching.Matched

#print axioms Qatlib.Concepts.SpinorSampling.Matching.Matched.finset_ordered_enumeration_count
