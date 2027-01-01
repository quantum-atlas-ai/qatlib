/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicBudget
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Grid
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive action off the well and equality with the physical action in the interior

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

/-- The phase has the orientation of the displacement from the starting well. -/
theorem Wing.pitch_sign (hw : Wing q t a b) (hx : x ∈ lane a b) :
    (a ≤ x → momentum q t x = pitch q t a b x) ∧
    (x ≤ a → momentum q t x = -pitch q t a b x) := by
  rw [hw.phase _ hx.1]
  exact ⟨fun h => abs_of_nonneg (arsinh_nonneg_iff.mpr
    (mul_nonneg (sub_nonneg.mpr h) (hw.incline_pos hx).le)),
    fun h => abs_of_nonpos (arsinh_nonpos_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hw.incline_pos hx).le))⟩

/-- Strict positivity in the entire punctured side, including outside the barrier. -/
theorem Wing.path_pos (hw : Wing q t a b) (hx : x ∈ lane a b) (he : x ≠ a) :
    0 < path q t a b x := by
  rcases lt_or_gt_of_ne he with h|h
  · have hi := (lane_convex a b).1 hx hw.center
    obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope (path q t a b) (pitch q t a b) h
      (fun _ hu => (hw.path_derivative (hi hu)).continuousAt.continuousWithinAt)
      (fun _ hu => hw.path_derivative (hi (Set.Ioo_subset_Icc_self hu)))
    have hn : pitch q t a b z < 0 := arsinh_neg_iff.mpr
      (mul_neg_of_neg_of_pos (sub_neg.mpr hz.2) (hw.incline_pos (hi (Set.Ioo_subset_Icc_self hz))))
    rw [path_zero,eq_div_iff (sub_pos.mpr h).ne'] at hd
    linarith only [hd,mul_neg_of_neg_of_pos hn (sub_pos.mpr h)]
  have hi := (lane_convex a b).1 hw.center hx
  obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope (path q t a b) (pitch q t a b) h
    (fun _ hu => (hw.path_derivative (hi hu)).continuousAt.continuousWithinAt)
    (fun _ hu => hw.path_derivative (hi (Set.Ioo_subset_Icc_self hu)))
  have hp : 0 < pitch q t a b z := arsinh_pos_iff.mpr
    (mul_pos (sub_pos.mpr hz.1) (hw.incline_pos (hi (Set.Ioo_subset_Icc_self hz))))
  rw [path_zero,eq_div_iff (sub_pos.mpr h).ne'] at hd
  linarith only [hd,mul_pos hp (sub_pos.mpr h)]

/-- On the inner side of the left well the signed action is the integral
of the paper's unsigned momentum. -/
theorem Wing.from_left (hw : Wing q t a b) (hx : x ∈ lane a b) (h : a ≤ x) :
    path q t a b x = primitive q t x-primitive q t a := by
  have hi := (lane_convex a b).1 hw.center hx
  have hd (z : ℝ) (hz : z ∈ Set.Icc a x) :
      HasDerivAt (fun y => path q t a b y-primitive q t y) 0 z := by
    have he := (hw.path_derivative (hi hz)).sub (primitive_deriv q hw.time.2 (hi hz).1)
    rwa [(hw.pitch_sign (hi hz)).1 hz.1,sub_self] at he
  obtain ⟨_,_,_,he⟩ := mean_step Set.ordConnected_Icc (Set.left_mem_Icc.mpr h)
    (Set.right_mem_Icc.mpr h) (P := fun _ => 0) hd
  rw [path_zero,mul_zero] at he
  linarith only [he]

/-- The right-well action runs in the opposite direction. -/
theorem Wing.from_right (hw : Wing q t a b) (hx : x ∈ lane a b) (h : x ≤ a) :
    path q t a b x = primitive q t a-primitive q t x := by
  have hi := (lane_convex a b).1 hx hw.center
  have hd (z : ℝ) (hz : z ∈ Set.Icc x a) :
      HasDerivAt (fun y => path q t a b y+primitive q t y) 0 z := by
    have he := (hw.path_derivative (hi hz)).add (primitive_deriv q hw.time.2 (hi hz).1)
    rwa [(hw.pitch_sign (hi hz)).2 hz.2,add_neg_cancel] at he
  obtain ⟨_,_,_,he⟩ := mean_step Set.ordConnected_Icc (Set.left_mem_Icc.mpr h)
    (Set.right_mem_Icc.mpr h) (P := fun _ => 0) hd
  rw [path_zero,mul_zero] at he
  linarith only [he]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
