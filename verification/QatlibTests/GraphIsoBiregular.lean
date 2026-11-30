/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GraphIsoBabai15.MainResults.BiregularIndependent

set_option warningAsError true

open Finset
open scoped BigOperators
open Qatlib.Papers.GraphIsoBabai15.MainResults

namespace QatlibTests.GraphIsoBiregular

private def nextEdge (x y : Fin 4) : Prop := y = x + 1

private instance : DecidableRel nextEdge := fun x y => inferInstanceAs (Decidable (y = x + 1))

private def alternate : Finset (Fin 4) := {0, 2}

private theorem alternate_independent :
    ∀ x ∈ alternate, ∀ y ∈ alternate, ¬ nextEdge x y := by decide

private theorem out_degree : ∀ x, (univ.filter (nextEdge x)).card = 1 := by decide

private theorem in_degree : ∀ y, (univ.filter (fun x => nextEdge x y)).card = 1 := by decide

example : (∑ x ∈ alternate, ∑ y ∈ univ \ alternate, if nextEdge x y then 1 else 0) = 2 := by
  simpa [alternate] using independent_set_outgoing_count nextEdge alternate alternate_independent 1 out_degree

example : 2 * alternate.card ≤ Fintype.card (Fin 4) :=
  independent_set_card_le_half nextEdge alternate alternate_independent 1 (by decide) out_degree in_degree

end QatlibTests.GraphIsoBiregular
