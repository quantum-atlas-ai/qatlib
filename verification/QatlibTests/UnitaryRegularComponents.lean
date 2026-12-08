/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.UnitaryDigraph.MainResults.RegularComponents

/-!
# Consumer for the strongly regular graph classification

The disconnected side of the equivalence gives at least two blocks. Each
block has exactly one more vertex than the common degree.
-/

set_option autoImplicit false

open Qatlib.Papers.UnitaryDigraph.MainResults.RegularComponents

namespace QatlibTests.UnitaryRegularComponents

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l μ : ℕ}

example (regular : G.IsSRGWith n k l μ) {s t : V} (separate : ¬ G.Reachable s t) :
    μ = 0 :=
  common_count_zero regular separate

example (regular : G.IsSRGWith n k l μ) (degree_pos : 0 < k)
    {s t : V} (separate : ¬ G.Reachable s t) :
    ∃ r m : ℕ, 1 < r ∧ 1 < m ∧ ∃ e : V ≃ Fin m × Fin r, ∀ u v,
      G.Adj u v ↔ (e u).2 = (e v).2 ∧ (e u).1 ≠ (e v).1 := by
  obtain ⟨r, hr, e, shape⟩ := (disconnected_iff_clique_union regular).mp ⟨s, t, separate⟩
  exact ⟨r, k + 1, hr, by omega, e, shape⟩

example : matching.IsSRGWith 4 1 0 0 := matching_srg

end QatlibTests.UnitaryRegularComponents
