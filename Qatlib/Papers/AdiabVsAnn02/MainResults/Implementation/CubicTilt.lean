/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicOperator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict comparison at the square-root scale inside the barrier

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

/-- Width of a well in the weight variable. -/
def widthAt (n : ℕ) := √(step n)

/-- This scale is positive at any positive size. -/
theorem width_pos (hn : 0 < n) : 0 < widthAt n := sqrt_pos.mpr (step_pos hn)

/-- Two factors of the width are one step of the lattice. -/
theorem width_sq (n : ℕ) : widthAt n^2 = step n :=
  sq_sqrt (by unfold step; positivity)

/-- The comparison tilts approach zero. -/
theorem width_limit : Tendsto widthAt atTop (𝓝 0) := by
  simpa using! step_limit.sqrt

/-- Unperturbed relative error estimate. -/
theorem Wing.untilted (hw : Wing q t a b) (hJ : Zone a b J) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ κ : ℝ, |κ| ≤ M → ∀ i : ℕ, Within J n i →
      |localValue q n (whenAt n t κ) (sample q n t a b κ 0) i-
        (bottom q t+step n*orderOne q t a b κ)| ≤ C*step n^2 := by
  obtain ⟨C,hc,h⟩ := hw.relative hJ M
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with n hn
  intro κ hk i hi
  simpa only [tiltShift,mul_zero,add_zero,sub_add_eq_sub_sub]
    using hn κ hk 0 (by norm_num) i hi

/-- A tilt of order n⁻¹ᐟ² supplies an arbitrarily large, signed correction
of order n⁻² already one well width from the center. -/
theorem Wing.tilted (hw : Wing q t a b) (hJ : Zone a b J) (M : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ κ : ℝ, |κ| ≤ M → ∀ i : ℕ, Within J n i →
      ∀ σ : ℝ, |σ| = 1 → widthAt n ≤ σ*(position n i-a) →
      bottom q t+step n*orderOne q t a b κ+C*step n^2 ≤
        localValue q n (whenAt n t κ) (sample q n t a b κ (σ*D*widthAt n)) i ∧
      localValue q n (whenAt n t κ) (sample q n t a b κ (-(σ*D*widthAt n))) i ≤
        bottom q t+step n*orderOne q t a b κ-C*step n^2 := by
  obtain ⟨B,hb,h⟩ := hw.relative hJ M
  obtain ⟨c,hc,hf⟩ := hw.speed_floor hJ
  let D := (C+B)/c
  have hd : 0 < D := by unfold D; positivity
  have he : c*D = C+B := mul_div_cancel₀ _ hc.ne'
  have ht : Tendsto (fun n => D*widthAt n) atTop (𝓝 0) := by
    simpa using width_limit.const_mul D
  refine ⟨D,hd,?_⟩
  filter_upwards [h,ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1]
    with n hm hn hn'
  intro κ hk i hi σ hs hy
  have hp := width_pos hn'
  have hh := step_pos hn'
  have hz : |σ*D*widthAt n| ≤ 1 := by
    rw [abs_mul,abs_mul,hs,one_mul,abs_of_pos hd,abs_of_pos hp]
    exact hn.le
  have h₁ := (abs_le.mp (hm κ hk _ hz i hi)).1
  have h₂ := (abs_le.mp (hm κ hk _ ((abs_neg _).trans_le hz) i hi)).2
  have hg := mul_le_mul hy (hf _ hi.2.2.1) hc.le (hp.le.trans hy)
  have hs' : step n^2*(C+B) ≤
      step n*((position n i-a)*speed q t a b (position n i)*(σ*D*widthAt n)) := by
    rw [← he]
    have hv := mul_le_mul_of_nonneg_right hg
      (show 0 ≤ step n*D*widthAt n by positivity)
    linear_combination hv - step n*c*D*(width_sq n)
  unfold tiltShift at h₁ h₂
  constructor <;> linarith only [h₁,h₂,hs']

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
