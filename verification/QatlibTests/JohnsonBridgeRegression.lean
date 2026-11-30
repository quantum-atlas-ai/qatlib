/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.WalkReduction.JohnsonBridge

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.WalkReduction.JohnsonBridge

example (x : Vertex 6 3) : (graph 6 3).dist x (marked 6 3) = distanceLayer x :=
  distance_eq_layer x

example (i : Fin 4) : 0 < layerCard 6 3 i := layer_card_pos (by decide) i

example (v : EuclideanSpace ℝ (Fin 4)) : ‖normalizedEmbedding 6 3 (by decide) v‖ = ‖v‖ :=
  (normalizedEmbedding 6 3 (by decide)).norm_map v

example (γ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    searchOperator 5 1 γ (normalizedEmbedding 5 1 (by decide) v) =
      normalizedEmbedding 5 1 (by decide) (compressedSearch 5 1 γ v) :=
  two_level_search (by decide) γ v

example (γ : ℝ) :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Vertex 6 3)) (energy : Fin 2 → ℝ),
      Orthonormal ℝ w ∧ ∀ c : Fin 2 → ℝ,
        searchOperator 6 3 γ (∑ i, c i • w i) = ∑ i, (energy i * c i) • w i :=
  two_mode_search (by decide) γ (Fin.castLEEmb (by decide))
