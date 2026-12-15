/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.CbDegreeBridge.CbForms

@[expose] public section
open Qatlib.Concepts.QueryComplexity.CbDegreeBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Concepts.QueryComplexity.CbDegreeBridge

def Corollary1_5CbDegLeQuery : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (D : Finset (Fin n → Bool)) (f : (Fin n → Bool) → ℝ)
    (ε : ℝ) (t : ℕ), 0 ≤ ε → 1 ≤ t →
    ComputesBiasOn D f ε t → cbDeg D f ε ≤ t

end Qatlib.Concepts.QueryComplexity.CbDegreeBridge
