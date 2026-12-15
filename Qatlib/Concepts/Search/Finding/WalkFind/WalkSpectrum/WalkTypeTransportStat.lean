/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.WalkFind.UniqueCollision.JohnsonWalk

@[expose] public section

/-!
# Johnson-walk type transport statement

`WalkTypeTransport` states that the span of the type vectors is preserved by the full Johnson
walk and the marked phase flip. It specifies their matrices in the reduced type coordinates
under explicit population conditions. See [Ambainis2007ElementDistinctness] for the mathematical
background.

## Main statements

* `WalkTypeTransport`: the walk and marked-flip transport identities.

## References

* [Ambainis, 2007][Ambainis2007ElementDistinctness]
-/

open Qatlib.Concepts.WalkFind.UniqueCollision
set_option autoImplicit false

namespace Qatlib.Concepts.WalkFind.WalkSpectrum

open Qatlib.Concepts.WalkFind.UniqueCollision

open Matrix

/-- The proposition that, under the stated size assumptions and `I.card = k`, the full walk and
marked flip act on type vectors with reduced matrices `jwWalk` and `jwFlipTilde`. -/
def WalkTypeTransport : Prop :=
  ∀ (k N r : ℕ), 1 ≤ k → k ≤ r → k < N - r →
    ∀ (I : Finset (Fin N)), I.card = k →
      (∀ jt : Fin (2 * k + 1),
        jwWalkBig N r *ᵥ jwPsiBigAt k N r I jt =
          ∑ i : Fin (2 * k + 1), jwWalk k N r i jt • jwPsiBigAt k N r I i) ∧
      (∀ jt : Fin (2 * k + 1),
        jwFlipBig k N r I *ᵥ jwPsiBigAt k N r I jt =
          ∑ i : Fin (2 * k + 1), jwFlipTilde k i jt • jwPsiBigAt k N r I i)

end Qatlib.Concepts.WalkFind.WalkSpectrum
