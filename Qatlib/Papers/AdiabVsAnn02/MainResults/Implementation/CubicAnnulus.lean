/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Support and boundary control for the localizing cutoff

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

/-- Grid step bounded by the diameter of the physical domain. -/
theorem step_le_one (hn : 0 < n) : step n ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg _)

/-- At a nonzero value of the cutoff both neighboring sites are still
in the interval where the comparison function solves its equation. -/
theorem Window.stencil (hw : Window a b r) (hh : step n ≤ r/2)
    (hi : mask a r n i ≠ 0) : Within (box a r) n i := by
  have h : |position n i-a| < 2*r := lt_of_not_ge fun he => hi (bump_zero hw.pos he)
  have he := abs_le.mp h.le
  have hp := hw.pos
  have h₀ : position n i ∈ box a r := mem_box.mpr (by linarith only [h,hp])
  have hn : 0 < i := by
    by_contra! hi'
    have := (hw.fits h₀).1.1
    simp [Nat.eq_zero_of_le_zero hi',position] at this
  refine ⟨hn,?_,h₀,?_⟩ <;> rw [mem_box,abs_le] <;> constructor <;>
    linarith only [hh,hp,show 0 ≤ step n by unfold step; positivity,he.1,he.2,prev_spacing n hn,next_spacing n i]

/-- An edge across which the cutoff varies stays away from its center,
uniformly in the rounding of the center to the grid. -/
theorem varying_edge (hr : 0 < r) (hh : step n ≤ r/2)
    (hi : mask a r n (i+1) ≠ mask a r n i) :
    |position n i-a| ∈ Set.Icc (r/2) (3*r) ∧
    |position n (i+1)-a| ∈ Set.Icc (r/2) (3*r) := by
  have he : abs (|position n (i+1)-a|-|position n i-a|) ≤ r/2 := by
    apply (abs_abs_sub_abs_le _ _).trans
    rw [sub_sub_sub_cancel_right,next_spacing,abs_of_nonneg (by unfold step; positivity : 0 ≤ step n)]
    exact hh
  have hl : r < |position n i-a| ∨ r < |position n (i+1)-a| := by
    by_contra! h
    exact hi ((bump_full hr h.2).trans (bump_full hr h.1).symm)
  have hu : |position n i-a| < 2*r ∨ |position n (i+1)-a| < 2*r := by
    by_contra! h
    exact hi ((bump_zero hr h.2).trans (bump_zero hr h.1).symm)
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  constructor <;> constructor
  · rcases hl with h|h <;> linarith only [h₁,h₂,h,hr]
  · rcases hu with h|h <;> linarith only [h₁,h₂,h,hr]
  · rcases hl with h|h <;> linarith only [h₁,h₂,h,hr]
  rcases hu with h|h <;> linarith only [h₁,h₂,h,hr]

/-- A constant upper bound on every bond of the physical path. -/
theorem bond_cap (hn : 1000000 ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) (hi : i ≤ n) :
    nextBond n i s ≤ 4 := by
  have h₀ : 0 < n := by omega
  obtain ⟨h₁,h₂⟩ := Tracking.position_bounds h₀ hi
  obtain ⟨h₃,h₄⟩ := Tracking.factor_bounds hn
  have hh : √((position n i+1/(n:ℝ))*(1-position n i)) ≤ 2 := by
    apply (sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    have he : position n i+1/(n:ℝ) ≤ 2 := (add_le_add h₂ (step_le_one h₀)).trans (by norm_num)
    exact (mul_le_mul he (sub_le_self _ h₁) (sub_nonneg.mpr h₂)
      (by norm_num)).trans (by norm_num)
  have ht : 0 ≤ 2*(1-s) := by linarith only [hs.2]
  rw [next_position h₀]
  apply le_trans (mul_le_mul (mul_le_of_le_one_right ht h₄) hh (sqrt_nonneg _) ht)
  linarith only [hs.1]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
