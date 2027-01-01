/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.PeakCorollaries
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.PathSinglePeaked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The single-basin path and equations (39) and (72)

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {n : ℕ} {W : Fin n → ℝ}

/-- The path has a vertex, and successive indices connect the entire graph. -/
theorem chain_connected (hn : 0 < n) : (SimpleGraph.pathGraph n).Connected := by
  cases n with
  | zero => omega
  | succ k => exact SimpleGraph.connected_pathGraph_add_one k

/-- Single-basin potentials give connected weak peaks in the physical ground state. -/
theorem chain_peak [NeZero n] (hs : IsSingleBasin (SimpleGraph.pathGraph n) W) :
    IsSinglePeaked (SimpleGraph.pathGraph n) (state (SimpleGraph.pathGraph n) W) :=
  prop5_path_isSinglePeaked _ _ (state_eq _ _) (state_pos (chain_connected (NeZero.pos n)) _) hs

/-- The improved estimate on a path of n vertices. -/
theorem chain_gap [Nontrivial (Fin n)] (hs : IsSingleBasin (SimpleGraph.pathGraph n) W) :
    1/((n:ℝ)-1)^2 ≤ separation (SimpleGraph.pathGraph n) W := by
  have hn : 0 < n := by simpa using (Fintype.card_pos (α := Fin n))
  let _ : NeZero n := ⟨hn.ne'⟩
  simpa only [Fintype.card_fin] using
    peak_gap (state_eq _ _) (state_pos (chain_connected hn) W) (chain_peak hs)

/-- Proposition 6 with the potential range and the stated path length convention. -/
theorem proposition_six [Nontrivial (Fin n)] (hs : IsSingleBasin (SimpleGraph.pathGraph n) W) :
    1/(2*(width W+2)*(n:ℝ)^2) ≤ separation (SimpleGraph.pathGraph n) W := by
  have hn : 1 < n := by simpa using (Fintype.one_lt_card (α := Fin n))
  exact (coarser (N := n) (by exact_mod_cast hn) (width_nonneg W) (by norm_num : (1:ℝ) ≤ 2)).trans
    (chain_gap hs)

/-- Equation (72), independent of the potential range, including the two-site graph. -/
theorem equation_72 [Nontrivial (Fin n)] (hs : IsSingleBasin (SimpleGraph.pathGraph n) W) :
    1/((n:ℝ)*(n-1)) ≤ separation (SimpleGraph.pathGraph n) W := by
  have hn : 1 < n := by simpa using (Fintype.one_lt_card (α := Fin n))
  have he : 1 < (n:ℝ) := by exact_mod_cast hn
  exact le_trans (one_div_le_one_div_of_le (by positivity : 0 < ((n:ℝ)-1)^2)
    (by nlinarith)) (chain_gap hs)

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
