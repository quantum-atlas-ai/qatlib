/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QMatchingFlow05.LayerBfs.PaddedListLowerBound

/-! # Strong connectivity, source graph layers, and a native query consumer -/

set_option autoImplicit false

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.QMatchingFlow05.LayerBfs
open Qatlib.Papers.QMatchingFlow05.LayerBfs.SparseGraph

namespace QatlibTests.PaddedListLayers

example (x : Input 7 7) : Fintype.card (Arc x) = 39 := card_arc x

example (x : Input 7 7) (i : Fin 7) (h : (x i).2 = false) :
    ReachIn x 3 .root (.target i) ∧ ¬ReachIn x 2 .root (.target i) :=
  ⟨target_reachable_in_three x i, fun hp => by simpa [h] using (target_two_steps_iff x i).mp hp⟩

example {W : Type} [Fintype W] [DecidableEq W] (A : SparseLayerAlgorithm 7 W) :
    (1 / 16 : ℝ) * 7 * Real.sqrt 7 ≤ QueryCount A.word := sparse_layer_query_lower (by decide) A

end QatlibTests.PaddedListLayers
