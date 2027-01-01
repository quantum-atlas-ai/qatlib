/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SegmentCost
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SegmentCount
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.FlatRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Closing the congestion argument on the finite path

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {n : ℕ} {i j k z : Fin n} {ψ W : Fin n → ℝ} {a E : ℝ}

namespace Segment

open SimpleGraph Canonical

/-- The ordered-pair upper bound on each edge, uniformly in its position. -/
theorem per_edge (hs : IsSinglePeaked (pathGraph n) ψ) (hp : ∀ i, 0 < ψ i)
    (hn : ∑ i, ψ i^2 = 1) (e : Fin n × Fin n) :
    load (routes n) ψ e ≤ (n:ℝ)*(n-1) := by
  rw [load,Fintype.sum_prod_type]
  exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    pair_bound hs hp e i j).trans (budget hn)

variable [Nontrivial (Fin n)]

/-- Equations (62)–(71) at the physical ground state, retaining both
orientations of every ordered-pair path. -/
theorem equation_71 (hs : IsSingleBasin (pathGraph n) W) :
    kappa (routes n) (state (pathGraph n) W) ≤ (n:ℝ)*(n-1) := by
  have h : 1 < n := by simpa using (Fintype.one_lt_card (α := Fin n))
  let _ : NeZero n := ⟨by omega⟩
  have hp := state_pos (chain_connected (by omega : 0 < n)) W
  apply (Finset.sup'_le_iff _ _).mpr
  exact fun e _ => per_edge (chain_peak hs) hp (normalized _ _) e

/-- The original route to (72), recording the intermediate congestion as well. -/
theorem path_bound (hs : IsSingleBasin (pathGraph n) W) :
    let K := kappa (routes n) (state (pathGraph n) W)
    0 < K ∧ K ≤ (n:ℝ)*(n-1) ∧
      1/K ≤ separation (pathGraph n) W ∧
      1/((n:ℝ)*(n-1)) ≤ separation (pathGraph n) W := by
  have hn : 0 < n := by simpa using (Fintype.card_pos (α := Fin n))
  obtain ⟨ha,hb⟩ := equation_60 (routes n) (state_eq _ W)
    (state_pos (chain_connected hn) W) (normalized _ W)
  have hc := equation_71 hs
  exact ⟨ha,hc,hb,(one_div_le_one_div_of_le ha hc).trans hb⟩

end Segment

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
