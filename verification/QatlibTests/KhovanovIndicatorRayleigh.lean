/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.KhovanovHom25.MainResults.Section8.IndicatorRayleigh
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.KhovanovHom25.MainResults
open Qatlib.Papers.KhovanovHom25

example (m : Fin 1 → Fin 2 × Fin 2) :
    GraphSpectrum.ground 1 1 0 m Fin.elim0 ≤
      4 * ((RepairModel.totalMin 1 0 m Fin.elim0 ({{0}} : Finset (Vertex 2)) : ℝ) +
        (cutWeight 1 m ({{0}} : Finset (Vertex 2)) : ℝ)) := by
  have hS : ({{0}} : Finset (Vertex 2)) ⊆ vertexSet 2 1 := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    subst v
    simp [vertexSet, Finset.mem_powersetCard]
  simpa using sector_ground_le_four_repair_cut 1 m Fin.elim0 ({{0}} : Finset (Vertex 2))
    hS (Finset.singleton_nonempty _)

example (m : Fin 1 → Fin 2 × Fin 2) :
    let hQ := sector_isHermitian 1 m Fin.elim0
    ∃ i : GraphSpectrum.Sector 2 1, (∀ j, hQ.eigenvalues i ≤ hQ.eigenvalues j) ∧
      hQ.eigenvalues i ≤
        4 * ((RepairModel.totalMin 1 0 m Fin.elim0 ({{0}} : Finset (Vertex 2)) : ℝ) +
          (cutWeight 1 m ({{0}} : Finset (Vertex 2)) : ℝ)) := by
  have hzero : ({0} : Vertex 2) ∈ vertexSet 2 1 := by
    simp [vertexSet, Finset.mem_powersetCard]
  obtain ⟨i, hi, S, _, _, hMin, hUpper⟩ :=
    sector_min_eigenvalue_le_four_cheeger 1 m Fin.elim0 ⟨{0}, hzero⟩
  refine ⟨i, hi, hUpper.trans (mul_le_mul_of_nonneg_left (?_) (by norm_num))⟩
  have hS : ({{0}} : Finset (Vertex 2)) ⊆ vertexSet 2 1 :=
    Finset.singleton_subset_iff.mpr hzero
  simpa using hMin {{0}} hS (Finset.singleton_nonempty _)
