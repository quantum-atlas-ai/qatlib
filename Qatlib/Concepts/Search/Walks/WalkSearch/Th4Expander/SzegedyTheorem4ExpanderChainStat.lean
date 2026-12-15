/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.TwoLevelLower
public import Qatlib.Concepts.Search.Walks.WalkSearch.Th4Expander.SzegedyTheorem4ExpanderChainDefs
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Regular-graph chain contract

`SzegedyTheorem4ExpanderChain` specifies the transition and preparation properties of
`expanderStep`. It assumes positive graph size and degree, symmetric adjacency, and constant
degree, and requires a symmetric transition matrix together with the precise support condition
for lifted basis states.

This contract supplies the regular-graph input to the Szegedy walk construction [Szegedy2004].

## Main statements

* `SzegedyTheorem4ExpanderChain`: normalization, symmetry, and frame support requirements.

## References

* [Szegedy, 2004][Szegedy2004]
-/

set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.WalkSearch.TwoLevelLower

open Matrix

namespace Qatlib.Concepts.WalkSearch.Th4Expander

/-- The contract that a nonempty symmetric regular graph of positive degree defines a symmetric
transition kernel and that its Szegedy frame is supported on the corresponding directed
edges. -/
def SzegedyTheorem4ExpanderChain : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool),
    0 < n → 0 < d →
    (∀ i j, adj i j = adj j i) →
    (∀ i, (Finset.univ.filter (fun j => adj i j)).card = d) →
    IsTransitionMatrix (expanderStep n d adj) ∧
    (∀ i j, expanderStep n d adj i j = expanderStep n d adj j i) ∧
    (∀ i : Fin n, ∀ p : Fin n × Fin n,
      (SzegedyIsometry (expanderStep n d adj) *ᵥ Ket i) p ≠ 0 →
        p.1 = i ∧ adj i p.2)

end Qatlib.Concepts.WalkSearch.Th4Expander
