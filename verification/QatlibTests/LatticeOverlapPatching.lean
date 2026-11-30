/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LatticeHam18.MainResults.LatticeSimulation.OverlapPatching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option warningAsError true

open scoped Matrix Matrix.Norms.L2Operator
open Qatlib.Papers.LatticeHam18.MainResults.Model
open Qatlib.Papers.LatticeHam18

private def lineDist (a b : Fin 3) : ℝ := |(a.val : ℝ) - b.val|

private abbrev bridge : Finset (Fin 3) := {1, 2}

private noncomputable def model : LocalHam (Fin 3) (Fin 1) lineDist where
  term X := if X = bridge then 1 else 0
  herm := by
    intro X
    split_ifs
    · exact Matrix.isHermitian_one
    · exact Matrix.isHermitian_zero
  strictly_local := by
    intro X
    by_cases hX : X = bridge
    · subst X
      right
      unfold diam
      rw [dite_eq_left (by decide : bridge.Nonempty)]
      apply Finset.sup'_le
      intro a ha
      apply Finset.sup'_le
      intro b hb
      fin_cases a <;> fin_cases b
      all_goals
        first
        | exact ((by decide : (0 : Fin 3) ∉ bridge) ha).elim
        | exact ((by decide : (0 : Fin 3) ∉ bridge) hb).elim
        | norm_num [lineDist]
    · exact Or.inl (ite_eq_right hX)
  norm_bound := by
    intro X
    split_ifs <;> simp
  ball_count := ⟨3, fun x => by simpa using Finset.card_le_univ (unitBall lineDist x)⟩

private theorem model_subHam_zero (S : Finset (Fin 3)) (hS : ¬bridge ⊆ S) :
    model.subHam S = 0 := by
  unfold LocalHam.subHam
  apply Finset.sum_eq_zero
  intro X hX
  have hNe : X ≠ bridge := fun h => hS (h ▸ (Finset.mem_filter.mp hX).2)
  simp [model, hNe]

example : bridge ∈ boundarySupports ({0, 1} : Finset (Fin 3)) {2} := by decide

example (t : ℝ) (ht : 0 ≤ t) :
    staticEvolution (model.subHam {0, 1}) t * (staticEvolution (model.subHam {1}) t)ᴴ *
      staticEvolution (model.subHam {1, 2}) t = staticEvolution (model.subHam {0, 1, 2}) t := by
  have hAB := model_subHam_zero {0, 1} (by decide)
  have hB := model_subHam_zero {1} (by decide)
  have hC := model_subHam_zero {2} (by decide)
  have hGap : ∀ a ∈ ({0} : Finset (Fin 3)), ∀ c ∈ ({2} : Finset (Fin 3)), 1 < lineDist a c := by
    intro a ha c hc
    simp only [Finset.mem_singleton] at ha hc
    subst a
    subst c
    norm_num [lineDist]
  have hCommLeft : Commute (model.subHam ({0} ∪ {1})) (model.subHam {2}) := by
    rw [hC]
    exact Commute.zero_right _
  have hCommMiddle : Commute (model.subHam {1}) (model.subHam {2}) := by
    rw [hC]
    exact Commute.zero_right _
  have hBound := overlap_patching_bound model {0} {1} {2} (by decide)
    (by change (if (∅ : Finset (Fin 3)) = bridge then 1 else 0) = 0; rw [ite_eq_right (by decide)])
    hGap hCommLeft hCommMiddle t 0 ht (by
      intro X _ s _
      have hZero : model.subHam ({0} ∪ {1}) = 0 := by simpa using hAB
      rw [hZero, hB, hC, sub_self]
      simp)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa using hBound
