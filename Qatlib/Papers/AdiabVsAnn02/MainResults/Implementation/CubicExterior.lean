/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicFloor
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Peaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed separation at the two outer boundary regions

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)

/-- The boundary region includes the endpoints and excludes the two wells. -/
def exterior (c : ℝ) :=
  Set.Icc (0:ℝ) 1 ∩ (Set.Iic c ∪ Set.Ici (1-c))

/-- Compactness of both collars. -/
theorem exterior_compact (c : ℝ) : IsCompact (exterior c) :=
  isCompact_Icc.inter_right (isClosed_Iic.union isClosed_Ici)

/-- A strictly positive depth gap on both compact boundary pieces. -/
theorem exterior_gap (hw : Wells q t θ φ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ exterior (margin (weight θ) (weight φ)),
      bottom q t+d < V q t x := by
  obtain ⟨hc,h₁,h₂⟩ := margin_bounds hw
  let c := margin (weight θ) (weight φ)
  have hz : 0 ∈ exterior c := ⟨⟨le_rfl,zero_le_one⟩,Or.inl hc.le⟩
  obtain ⟨u,hu,h⟩ := (exterior_compact c).exists_isMinOn ⟨0,hz⟩ (f := V q t)
    (by unfold V K gSym; fun_prop)
  have he : bottom q t < V q t u := by
    apply (bottom_le q t hu.1).lt_of_ne
    intro he
    have hb : Best q t u := ⟨hu.1,fun _ hx => he.symm.le.trans (bottom_le q t hx)⟩
    have hl := (locations hw).2.2
    have hd : u ≤ c ∨ 1-c ≤ u := hu.2
    unfold c at hd
    rcases belongs hw hb with h₃|h₃ <;> rcases hd with h₄|h₄ <;>
      linarith only [h₁,h₂,h₃,h₄,hc,hl]
  refine ⟨(V q t u-bottom q t)/2,half_pos (sub_pos.mpr he),?_⟩
  intro x hx
  exact lt_of_lt_of_le (by linarith only [he] : bottom q t+(V q t u-bottom q t)/2 < V q t u)
    (h hx)

/-- The finite row sums remain separated from the bottom at both ends.
Use the full boundary limit here since a smooth expansion fails at x=0 and x=1. -/
theorem exterior_rows (hw : Wells q t θ φ) (M : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ κ : ℝ, |κ| ≤ M →
      ∀ i : ℕ, i ≤ n → position n i ∈ exterior (margin (weight θ) (weight φ)) →
        bottom q t+d ≤ floorAt q n (whenAt n t κ) i := by
  obtain ⟨d,hd,h⟩ := exterior_gap hw
  refine ⟨d,hd,?_⟩
  apply all_limits
  intro U hU
  apply all_choices
  intro S
  apply Ultrafilter.eventually_imp.mpr
  intro hs
  obtain ⟨κ,_,hk⟩ := compact_limit (S := S) (hs.mono fun _ he => abs_le.mp he)
  apply all_choices
  intro I
  apply Ultrafilter.eventually_imp.mpr
  intro hi
  apply Ultrafilter.eventually_imp.mpr
  intro he
  obtain ⟨x,_,hx⟩ := site_limit hU hi
  have hu := (exterior_compact _).isClosed.mem_of_tendsto hx he
  exact ((floor_limit q hU (when_limit hU hk t) hi hx).eventually
    (lt_mem_nhds (h x hu))).mono fun _ ht => ht.le

/-- The physical distance to the nearer well is at most one. -/
theorem nearest_le (hw : Wells q t θ φ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    nearest (weight θ) (weight φ) x ^2 ≤ 1 := by
  apply pow_le_one₀ (nearest_nonneg _ _ _)
  apply le_trans (min_le_left _ _)
  obtain ⟨ha,hb⟩ := (locations hw).1
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,ha,hb]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
