/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.HighKinetic
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.EscapeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Even a uniformly gapped single-peak family can lose the target amplitude

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Escape

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
open scoped InnerProductSpace
variable {A B : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {v z : EuclideanSpace ℂ V} {q : ℝ → EuclideanSpace ℂ V} {F : ℝ → ℝ}

variable [Nontrivial V]

/-- The second energy on the final quarter exceeds a localized trial by at least one half. -/
theorem second_target (hxy : x ≠ y) (ha : 8*(Fintype.card V:ℝ)^2 ≤ a)
    (hs : s ∈ Icc (3/4:ℝ) 1) :
    (1-s)*((Fintype.card V:ℝ)-1)+1/2 ≤ second (path_real ⊤ (heights x y a) s) := by
  have hn : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := V)).le
  apply second_site _ x
  intro u hu
  rw [path_form,Complete.form,diagonal_split hxy hu,split_mass u y]
  exact final_quarter _ _ _ _ _ _ hn ha (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (collective u y) hs

/-- The complete-graph gap stays at least 1/4 on the entire closed path.
Neither degeneracy nor a narrow avoided crossing is responsible for the low success probability. -/
theorem steady_gap (hxy : x ≠ y) (ha : 8*(Fintype.card V:ℝ)^2 ≤ a)
    (hs : s ∈ Icc (0:ℝ) 1) :
    1/4 ≤ pathGap ⊤ (heights x y a) s := by
  have hz : heights x y a x = 0 := by simp [heights]
  rcases le_total s (3/4) with he|he
  · have hp (i : V) : 0 ≤ heights x y a i := by
      have h : 0 ≤ a := le_trans (by positivity) ha
      unfold heights
      split <;> first | exact le_rfl | split <;> first | exact zero_le_one | exact h
    exact le_trans (by linarith) (Complete.early hp hz hs.1)
  have hu := path_trial ⊤ (heights x y a) s x
  rw [Complete.degree,hz] at hu
  unfold pathGap
  linarith only [hu,second_target hxy ha (show s ∈ Icc (3/4:ℝ) 1 from ⟨he,hs.2⟩)]

/-- All hypotheses for the family, including the stronger interpretation at s = 1. -/
theorem instance_data (hxy : x ≠ y) :
    let W := heights x y (wall (Fintype.card V))
    (⊤ : SimpleGraph V).Connected ∧ IsSingleBasin ⊤ W ∧ AtLeast W x 1 ∧
    pathGap ⊤ W 1 = 1 ∧
    (∀ r ∈ Ico (0:ℝ) 1, PeakedAt ⊤ W r) ∧
    IsSinglePeaked ⊤ (Pi.single x (1:ℝ)) ∧
    (∀ r ∈ Icc (0:ℝ) 1, 1/4 ≤ pathGap ⊤ W r) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hm := wall_large hn
  have ha : 1 ≤ wall (Fintype.card V) :=
    (by nlinarith [show 1 ≤ (Fintype.card V:ℝ) by exact_mod_cast hn] :
      (1:ℝ) ≤ 8*(Fintype.card V:ℝ)^2).trans hm
  have he := separation_one x y ha
  exact ⟨SimpleGraph.connected_top,Complete.basin _,he,
    final_gap ⊤ zero_lt_one he (next_site hxy _),fun _ hr => Complete.physical _ hr.2,
    Complete.peaked _,fun _ hr => steady_gap hxy hm hr⟩

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
