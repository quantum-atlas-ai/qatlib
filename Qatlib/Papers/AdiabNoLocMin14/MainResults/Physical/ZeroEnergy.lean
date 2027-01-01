/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.TwoLobes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The positive vector at energy zero is the simple ground direction

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ}


namespace Caterpillar

open Qatlib.Concepts.GraphLaplacian.LaplacianPsd

/-- A singleton neighborhood fixes both the combinatorial degree and the sum. -/
theorem one_row {x y : Tree k} (h : neighbors x = {y}) (f : Tree k → ℝ) :
    (graph k).degree x = 1 ∧ ∑ z ∈ (graph k).neighborFinset x, f z = f y := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,around,h]
  exact ⟨Finset.card_singleton _,Finset.sum_singleton _ _⟩

/-- Check the row equations including the two kinds of leaves. -/
theorem row (x : Tree k) :
    ((graph k).degree x+cost x)*wave x =
      ∑ y ∈ (graph k).neighborFinset x, wave y := by
  induction x using sites with
  | center => exact apex_eq k
  | inner b =>
    obtain ⟨hd,hs⟩ := one_row (x := middle (k := k) b) (y := apex) rfl wave
    rw [hd,hs,cost,wave,wave]
    norm_num
    ring
  | ends s =>
    obtain ⟨hd,hs⟩ := one_row (x := tip (k := k) s) (y := beam s 0) rfl wave
    rw [hd,hs,cost,wave,wave]
    norm_num
  | spine s i => exact beam_eq s i
  | leaves s i b =>
    obtain ⟨hd,hs⟩ := one_row (x := leaf s i b) (y := beam s i) rfl wave
    have h : 0 < ratio i := lt_trans (by norm_num) (ratio_range i).1
    rw [hd,hs,cost,wave,wave,Nat.cast_one]
    field_simp
    ring

/-- Equation (9) solves the full graph equation. -/
theorem zero_energy (k : ℕ) : IsEigenstate (graph k) cost wave 0 := by
  funext i
  rw [hamiltonian_mulVec,degree_eq_mathlib,row,sub_self,Pi.smul_apply,zero_smul]

/-- The ground energy is zero, and the space of real ground directions is a line. -/
theorem ground_line (k : ℕ) : level (graph k) cost = 0 ∧
    ∀ f, IsEigenstate (graph k) cost f 0 → ∃ c : ℝ, f = c • wave := by
  have he := zero_energy k
  have hl := lowest_of_pos he wave_pos
  refine ⟨hl.symm,fun f hf => span_pos (descent k).connected he wave_pos ?_⟩
  rwa [← hl]

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
