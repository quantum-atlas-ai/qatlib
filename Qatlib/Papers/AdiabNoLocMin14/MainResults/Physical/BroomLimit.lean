/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BroomGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of a size-only inverse-square gap under the half-open condition

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ} {r E s a : ℝ}

namespace Broom

open SimpleGraph

/-- A complete verification at size 2k+1 with fixed potential range and terminal separation. -/
theorem admissible (hk : 2 ≤ k) :
    (graph k).Connected ∧ IsSingleBasin (graph k) cost ∧
    AtLeast (cost : Sites k → ℝ) (rod 0) 1 ∧ width (cost : Sites k → ℝ) = 2 ∧
    pathGap (graph k) cost 1 = 1 ∧
    (∀ s ∈ Ico (0:ℝ) 1, PeakedAt (graph k) cost s) ∧
    ¬IsSinglePeaked (graph k) (Pi.single (rod 0) (1:ℝ)) := by
  have hn : 1 ≤ k := by omega
  exact ⟨connected k,basin k,minimum k,range hn,terminal hn,along hn,ends_split hk⟩

/-- The witness gap times the square of the vertex count is at most 48/k. -/
theorem scaled (hk : 1 ≤ k) :
    pathGap (graph k) cost (witness k)*(Fintype.card (Sites k):ℝ)^2 ≤ 48/k := by
  refine (mul_le_mul_of_nonneg_right (upper hk) (sq_nonneg _)).trans ?_
  rw [size]
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- No fixed positive coefficient in front of N⁻² can hold uniformly over this family. -/
theorem arbitrarily_small (hc : 0 < a) :
    ∀ᶠ k in atTop, ∃ s ∈ Ico (0:ℝ) 1,
      pathGap (graph k) cost s < a/(Fintype.card (Sites k):ℝ)^2 := by
  have ht : Tendsto (fun k : ℕ => 48/(k:ℝ)) atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 48
  filter_upwards [eventually_ge_atTop 2,ht.eventually (gt_mem_nhds hc)] with k hk hx
  have hn : 1 ≤ k := by omega
  refine ⟨witness k,witness_mem hn,?_⟩
  exact (lt_div_iff₀ (by positivity)).mpr ((scaled hn).trans_lt hx)

end Broom

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
