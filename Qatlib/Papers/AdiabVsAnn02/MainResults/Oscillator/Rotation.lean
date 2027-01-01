/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Direction
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Fit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform variation and excitation penalty of the local root direction
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Squared directional variation in oscillator coordinates. -/
def turn (n : ℕ) (s : ℝ) := 8*(core n/(1-s))^2

/-- Local unit vector on the physical chain. -/
def ray (n : ℕ) (s : ℝ) (i : ℕ) := direction (axisRatio n s i)

/-- One layer changes the exact local root ratio by at most twice
the inverse total transverse field. -/
theorem ratio_step (hs : s ∈ Set.Ioo (0:ℝ) 1) (n i : ℕ) :
    |axisRatio n s (i+1)-axisRatio n s i| ≤ 2*core n^3/(1-s) := by
  have h₁ : argument n (i+1)-argument n i = -core n^3 := by
    rw [argument,argument,pos_eq,pos_eq,increment,mesh]
    ring
  have hh := radial_lip hs.2 (argument n i) (argument n (i+1))
  have hp := pow_pos (core_pos n) 3
  rw [h₁,abs_mul,abs_neg,abs_of_pos hp,abs_of_pos hs.1] at hh
  rw [axisRatio,axisRatio,ratio,ratio,← sub_div,abs_div,abs_of_pos (sub_pos.mpr hs.2)]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hs.2.le)
  have ht := mul_le_of_le_one_left hp.le hs.2.le
  exact abs_le.mpr ⟨by linarith only [ht,hp,(abs_le.mp hh).1,congrArg (s * ·) h₁],
    by linarith only [ht,(abs_le.mp hh).2,congrArg (s * ·) h₁]⟩

/-- The exact minimizing root direction changes by less than one mesh
step times a vanishing factor. -/
theorem ray_step (hs : s ∈ Set.Ioo (0:ℝ) 1) (n i : ℕ) :
    mass₂ (ray n s (i+1)-ray n s i) ≤ turn n s*mesh n^2 := by
  have hp (i : ℕ) : 0 < axisRatio n s i := ratio_pos hs.2 _
  refine (direction_distance (hp (i+1)) (hp i)).trans ?_
  have hh := pow_le_pow_left₀ (abs_nonneg _) (ratio_step hs n i) 2
  rw [sq_abs] at hh
  apply (mul_le_mul_of_nonneg_left hh zero_le_two).trans_eq
  rw [turn,mesh]
  ring

/-- The variation factor vanishes along every critical sequence. -/
theorem Window.turn_zero (w : Window U S α β) :
    Tendsto (fun n => turn n (S n)) U (𝓝 0) := by
  have hh := (core_zero w.large).div ((tendsto_const_nhds (x := (1:ℝ))).sub w.time)
    (sub_pos.mpr split_in.2).ne'
  simpa only [zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using! (hh.pow 2).const_mul 8

/-- Quantitative suppression of the local excited spin, uniformly over the chain. -/
theorem root_loss (hs : s < 1) (n i : ℕ) (v : ℝ × ℝ) :
    mass₂ v-pair₂ (ray n s i) v^2 ≤
      core n^4/(1-s)*(penalty n s i*deviation (axisRatio n s i) v^2) := by
  have hh : 0 < axisRatio n s i := ratio_pos hs _
  have hp := sub_pos.mpr hs
  have hd := core_pos n
  have he : core n^4/(1-s)*penalty n s i = 1/(2*axisRatio n s i) := by
    rw [penalty,rootHop,drive]
    field_simp
    linarith only [core_cube n]
  rw [ray,direction_loss,← mul_assoc,he,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by linarith only [sq_nonneg (1-axisRatio n s i)])

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
