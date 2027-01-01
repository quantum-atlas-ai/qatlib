/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact neighboring ratios of the tilted semiclassical modes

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

variable {J : Set ℝ} {L M R ζ : ℝ}

/-- The mesh is positive at every nonempty bit count. -/
theorem step_pos (hn : 0 < n) : 0 < step n := by unfold step; positivity

/-- Inverse relation in physical size. -/
theorem size_step (hn : 0 < n) : (n:ℝ)*step n = 1 := by
  unfold step
  field_simp

/-- The mesh tends to zero. -/
theorem step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

private theorem normalize_defect (hh : 0 < h) (he : |x| ≤ C*h^2) :
    ∃ d : ℝ, |d| ≤ C ∧ x = h^2*d := by
  refine ⟨x/h^2,?_,(mul_div_cancel₀ _ (pow_pos hh 2).ne').symm⟩
  rwa [abs_div,abs_of_pos (pow_pos hh 2),div_le_iff₀ (pow_pos hh 2)]

/-- A uniform logarithmic ratio estimate including the nearest mesh points
to either side of the turning point. -/
theorem Wing.neighbor (hw : Wing q t a b) (hJ : Zone a b J) (M : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 0 < n → ∀ κ : ℝ, |κ| ≤ M →
      ∀ ζ σ : ℝ, |σ| = 1 → ∀ x ∈ J, ∀ y ∈ J, y-x = σ*step n →
        ∃ d : ℝ, |d| ≤ L ∧ wave q n t a b κ ζ y =
          wave q n t a b κ ζ x*
            ratioAt (-(σ*pitch q t a b x)) (increment q t a b κ ζ σ x) d (step n) := by
  obtain ⟨A,hA,h₁⟩ := hw.action_error hJ
  obtain ⟨B,hB,h₂⟩ := hw.gain_error hJ M
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro n hn κ hk ζ σ hσ x hx y hy hxy
  have hs := step_pos hn
  have h₃ := h₁ x hx y hy
  have h₄ := h₂ κ hk x hx y hy
  have ha : |y-x| = step n := by rw [hxy,abs_mul,hσ,one_mul,abs_of_pos hs]
  have hb : (y-x)^2 = step n^2 := by rw [← sq_abs (y-x),ha]
  rw [ha,hb,hxy] at h₃
  rw [ha,hxy] at h₄
  have hc := abs_add_le _ _ |>.trans (add_le_add
    (show |-(n:ℝ)*(path q t a b y-path q t a b x-σ*step n*pitch q t a b x-
        step n^2*deriv (pitch q t a b) x/2)| ≤ A*step n^2 by
      rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
      apply (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)).trans_eq
      linear_combination A*step n^2*(size_step hn)) h₄)
  rw [← add_mul] at hc
  obtain ⟨d,hd,he⟩ := normalize_defect hs hc
  refine ⟨d,hd,?_⟩
  unfold wave ratioAt increment
  rw [← exp_add]
  congr 1
  linear_combination he + ζ*hxy +
    (-(σ*pitch q t a b x)-step n*deriv (pitch q t a b) x/2)*(size_step hn)

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
