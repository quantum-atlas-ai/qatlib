/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CliquePart04.Partition.Obstruction

open Qatlib.Papers.CliquePart04

example : HasCliquePartition counterGraph 6 4 :=
  counter_graph_has_partition

example : Nat.card {x // counterGreen x} = 4 :=
  counter_graph_colours.2.1

example : ¬ HasCliquePartition (⊥ : SimpleGraph (Fin 2)) 1 2 :=
  no_clique_partition_of_independent_embedding _ (Function.Embedding.refl _) (by simp)
