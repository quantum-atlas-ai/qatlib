/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HyperSpar25.CutTransfer
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open Qatlib.Foundations.HypergraphCuts.Hyperedges
open Qatlib.Papers.HyperSpar25.CutTransfer

private def access : EdgeAccess (Fin 3) Unit 4 where
  entries _ := [0, 1, 2]
  nodup _ := by decide
  length_le _ := by decide
  weight _ := 7
  nonneg _ := by norm_num

private def shore (v : Fin 3) : Bool := v == 0

example : access.vertex () 3 = none := rfl

example : (access.hypergraph.vertices ()).card = 3 := access.card_vertices_eq_size ()

example : access.hypergraph.energy (indicator shore) = 7 := by
  rw [Hypergraph.energy_indicator]
  have hc : Crosses (access.hypergraph.vertices ()) shore := by
    exact ⟨⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩⟩
  have hw : access.hypergraph.cutWeight shore = access.hypergraph.weight () := by
    simp [Hypergraph.cutWeight, hc]
  exact hw.trans rfl

example : ¬ ((4 : ℝ) * Real.sqrt (24 * 6 * 4) ≤ 4 * (Real.sqrt (24 * 6) / (3 / 4))) := by
  rw [setup_le_sampling_iff _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
