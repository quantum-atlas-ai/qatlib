/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Local
public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Edge
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Maximum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The exact depth-one maximum on rings of length at least four

The cost angle π/4 and mixer angle π/8 attain
three quarters per edge. The product of two sines is at most one,
so this value is the maximum on the full angle domain.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Real SimpleGraph Optimization OneStep

/-- Every vector of length one is represented by its only entry. -/
theorem singleton (β : Fin 1 → ℝ) : single (β 0) = β :=
  funext fun i => congrArg β (Subsingleton.elim 0 i)

/-- The four-site tree value in the original normalization. -/
theorem path_one (β γ : ℝ) :
    pathValue (single β) (single γ) = 1/2 + sin (4*β) * sin (2*γ)/4 := by
  obtain ⟨hc,hd⟩ := connected_regular 1
  have hn : 2*1+2 ≤ Fintype.card (Fin (1+3)) := by simp
  have ha : (cycleGraph (1+3)).Adj 0 (0+1) := adj_iff.mpr (Or.inr rfl)
  rw [← common_edge hd hc hn _ _ ha,arbitrary_edge _ _ ha,hd,hd,
    no_common (no_collision hd hc hn) ha,formula,sin_two_mul γ]
  norm_num
  ring

/-- The sharp upper bound for every pair of physical angles. -/
theorem path_one_bound (β γ : Fin 1 → ℝ) : pathValue β γ ≤ 3/4 := by
  have h : sin (4*β 0) * sin (2*γ 0) ≤ 1 :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
        (abs_sin_le_one _))
  have he := path_one (β 0) (γ 0)
  rw [singleton,singleton] at he
  linarith only [h,he]

/-- A pair of maximizing angles lies in the original compact box. -/
theorem depth_one_angles : (single (π/8),single (π/4)) ∈ box 1 := by
  refine ⟨⟨fun _ => ?_,fun _ => ?_⟩,fun _ => ?_,fun _ => ?_⟩
  · change 0 ≤ π/8
    linarith only [pi_pos]
  · change 0 ≤ π/4
    linarith only [pi_pos]
  · change π/8 ≤ π
    linarith only [pi_pos]
  · change π/4 ≤ 2*π
    linarith only [pi_pos]

/-- The physical one-layer mean attains the value reported in Section IV. -/
theorem depth_one_mean {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hn : 4 ≤ Fintype.card V) :
    (Graph.instanceOf G).mean (single (π/8)) (single (π/4)) = Fintype.card V * (3/4:ℝ) := by
  rw [mean_path hd hc hn,path_one,show 4*(π/8) = π/2 by ring,
    show 2*(π/4) = π/2 by ring,sin_pi_div_two]
  ring

/-- Exact optimization over the compact two-angle box for every
connected two-regular graph with at least four vertices. -/
theorem depth_one_maximum {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hn : 4 ≤ Fintype.card V) :
    maximum (Graph.instanceOf G) 1 = Fintype.card V * (3/4:ℝ) := by
  apply le_antisymm
  · obtain ⟨a,_,ha⟩ := (maximum_attained (Graph.instanceOf G) 1).1
    rw [← ha,objective,mean_path hd hc hn]
    exact mul_le_mul_of_nonneg_left (path_one_bound _ _) (Nat.cast_nonneg _)
  · have hl := le_maximum (Graph.instanceOf G) depth_one_angles
    simp only [objective,depth_one_mean hd hc hn] at hl
    exact hl

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
