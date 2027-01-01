/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BroomSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All positive ground states on the half-open interval are single-peaked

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

/-- A peak set contained in a singleton is preconnected. -/
theorem unique_site {ψ : Sites k → ℝ} (z : Sites k)
    (h : ∀ x, IsLocalMax (graph k) ψ x → x = z) : IsSinglePeaked (graph k) ψ := by
  intro x y
  have he : x = y := Subtype.ext ((h _ x.property).trans (h _ y.property).symm)
  subst y
  exact ⟨.nil⟩

/-- The three placements of the peaks are the center, the entire rod, and the far tip. -/
theorem peaked (hk : 1 ≤ k) {ψ : Sites k → ℝ} (he : IsEigenstate (graph k) (field r) ψ E)
    (hp : ∀ i, 0 < ψ i) (hr : 0 < r) : IsSinglePeaked (graph k) ψ := by
  rcases lt_trichotomy E r with h|h|h
  · exact unique_site _ (falls hk he hp hr h)
  · subst E
    exact with_rod _ (flat_peak hk he hp hr)
  · exact unique_site _ (rises hk he hp hr h)

/-- The initial constant vector and then the true instantaneous ground states
supply single-peak witnesses, all the way up to but excluding the final time. -/
theorem along (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : PeakedAt (graph k) cost s := by
  rcases hs.1.eq_or_lt with hz|hz
  · subst s
    refine ⟨1,0,fun i => zero_lt_one,?_,?_⟩
    · funext i
      simp [pathOp,SimpleGraph.lapMatrix_mulVec_apply]
    · apply with_rod
      intro i j _
      exact le_rfl
  · have hr : 0 < s/(1-s) := div_pos hz (sub_pos.mpr hs.2)
    let W := rescaled (cost : Sites k → ℝ) s
    have hp := state_pos (connected k) W
    exact ⟨_,_,hp,path_ground _ _ hs.2,peaked hk (state_eq _ (field _)) hp hr⟩

/-- The final gap remains exactly one. -/
theorem terminal (hk : 1 ≤ k) : pathGap (graph k) cost 1 = 1 := by
  let _ : Nontrivial (Sites k) := ⟨rod 0,leaf ⟨0,hk⟩,by simp [rod,leaf]⟩
  apply final_gap _ zero_lt_one (minimum k) (y := rod (Fin.last k))
  simp [cost,show Fin.last k ≠ 0 from by simp [Fin.ext_iff,show k ≠ 0 by omega]]

end Broom

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
