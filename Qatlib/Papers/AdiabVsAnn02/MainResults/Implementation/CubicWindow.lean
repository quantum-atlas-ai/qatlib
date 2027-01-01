/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicForm
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local cutoffs whose energy cost is quadratic in the mesh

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

/-- The support, the varying annulus and its neighboring mesh points fit
in a single compact interval. -/
def box (a r : ℝ) := Set.Icc (a-4*r) (a+4*r)

/-- Small two-sided window at an interior well. -/
structure Window (a b r : ℝ) : Prop where
  pos : 0 < r
  fits : box a r ⊆ lane a b

/-- Every well admits such a cutoff. -/
theorem Wing.window (hw : Wing q t a b) : ∃ r : ℝ, Window a b r := by
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((lane_open _ _).mem_nhds hw.center)
  rw [Real.closedBall_eq_Icc] at h
  refine ⟨δ/4,by positivity,?_⟩
  rwa [box,show 4*(δ/4) = δ by ring]

/-- The whole closed box is a zone for the analytic estimates. -/
theorem Window.zone (h : Window a b r) : Zone a b (box a r) :=
  ⟨isCompact_Icc,Set.ordConnected_Icc,h.fits⟩

/-- Absolute-value description of the expanded interval. -/
theorem mem_box : x ∈ box a r ↔ |x-a| ≤ 4*r := by
  rw [box,Set.mem_Icc,abs_le]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith only [h,k]

/-- Equals one on the smaller window and vanishes outside its double. -/
def bump (a r x : ℝ) := min 1 (max 0 ((2*r-|x-a|)/r))

/-- The sampled cutoff. -/
def mask (a r : ℝ) (n i : ℕ) := bump a r (position n i)

/-- Values lie between zero and one. -/
theorem bump_bounds (a r x : ℝ) : bump a r x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

/-- The central window is retained without modification. -/
theorem bump_full (hr : 0 < r) (hx : |x-a| ≤ r) : bump a r x = 1 :=
  min_eq_left (le_max_of_le_right ((le_div_iff₀ hr).mpr (by linarith only [hx])))

/-- No value beyond double the window contributes. -/
theorem bump_zero (hr : 0 < r) (hx : 2*r ≤ |x-a|) : bump a r x = 0 := by
  rw [bump,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hr.le),
    min_eq_right zero_le_one]

private theorem bump_side (hr : 0 < r) (x y a : ℝ) :
    bump a r x-bump a r y ≤ |x-y|/r := by
  have hd := div_nonneg (abs_nonneg (x-y)) hr.le
  have he : (2*r-|x-a|)/r-(2*r-|y-a|)/r ≤ |x-y|/r := by
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hr.le
    linarith only [abs_sub_le y x a,abs_sub_comm x y]
  have hu := (bump_bounds a r x).2
  by_cases h : 1 ≤ max 0 ((2*r-|y-a|)/r)
  · rw [show bump a r y = 1 from min_eq_left h]
    exact (sub_nonpos.mpr hu).trans hd
  rw [bump,bump,min_eq_right (not_le.mp h).le,sub_le_iff_le_add]
  apply (min_le_right _ _).trans
  exact max_le (add_nonneg hd (le_max_left _ _))
    ((sub_le_iff_le_add.mp he).trans (add_le_add_right (le_max_right _ _) _))

/-- Neighboring values differ by at most one mesh divided by the radius. -/
theorem mask_step (hr : 0 < r) (a : ℝ) (n i : ℕ) :
    |mask a r n (i+1)-mask a r n i| ≤ step n/r := by
  have hs := bump_side hr (position n (i+1)) (position n i) a
  have ht := bump_side hr (position n i) (position n (i+1)) a
  rw [abs_sub_comm] at ht
  rw [next_spacing,abs_of_nonneg (by unfold step; positivity : 0 ≤ step n)] at hs ht
  rw [abs_le]
  exact ⟨by unfold mask; linarith only [ht],hs⟩

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
