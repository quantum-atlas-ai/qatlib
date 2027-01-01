/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Regularity
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic growth and inverse-square-root peak localization
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L : ℝ}

/-- Difference-of-squares lower bound on the nonnegative axis. -/
theorem cosh_growth (hu : 0 ≤ u) (h : u ≤ v) : (v^2-u^2)/2 ≤ cosh v-cosh u := by
  let y := (v+u)/2
  let z := (v-u)/2
  have hy : 0 ≤ y := div_nonneg (add_nonneg (hu.trans h) hu) (by norm_num)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h) (by norm_num)
  have hh := mul_le_mul (self_le_sinh_iff.mpr hy) (self_le_sinh_iff.mpr hz) hz
    (sinh_nonneg_iff.mpr hy)
  have hs : v = y+z := by unfold y z; ring
  have ht : u = y-z := by unfold y z; ring
  have hk : cosh v-cosh u = 2*(sinh y*sinh z) := by
    rw [hs,ht,cosh_add,cosh_sub]
    ring
  rw [hk,show (v^2-u^2)/2 = 2*(y*z) by unfold y z; ring]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

/-- The leading bond is bounded away from zero on the entire band. -/
theorem bond_lower (ht : t < 1) (hc : 0 < c) (hu : u ∈ band c) :
    2*(1-t)*c ≤ bond t u :=
  mul_le_mul_of_nonneg_left (root_range hc hu).1 (by linarith only [ht])

/-- The scalar excess is at least a positive constant times the phase squared. -/
theorem coercive (q : ℕ) (ht : t < 1) (hc : 0 < c) (hu : u ∈ band c) :
    2*(1-t)*c*momentum q t u^2 ≤ V q t u-bottom q t := by
  have hi := interior hc hu
  have hg := cosh_growth le_rfl (momentum_nonneg q ht hi)
  rw [cosh_zero] at hg
  have hh := mul_le_mul_of_nonneg_left hg (bond_pos ht hi).le
  have hl := mul_le_mul_of_nonneg_right (bond_lower ht hc hu) (sq_nonneg (momentum q t u))
  linarith only [hh,hl,eikonal q ht hi,dispersion q t u]

/-- An explicit coefficient for the squared distance from a peak to
the nearer well in the limiting pair. -/
def peakRadius (q : ℕ) (t a b c L : ℝ) := L^2*rowConstant q a b/(2*(1-t)*c)

/-- At a peak the distance to the nearer well is of order at most n⁻¹ᐟ². -/
theorem Frame.localize (hw : Wells q t θ φ) (h : Frame q n s t (weight θ) (weight φ) x)
    (hr : Regularity q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L)
    (hi : Peak n x i) (hu : position n i ∈ band (margin (weight θ) (weight φ))) :
    nearest (weight θ) (weight φ) (position n i)^2 ≤
      peakRadius q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L/n := by
  have hc := (margin_bounds hw).1
  have hh := (coercive q hw.1.2 hc hu).trans (h.at_peak hw hi hu)
  have he := pow_le_pow_left₀ (nearest_nonneg _ _ _) (hr.2.2.1 _ hu) 2
  rw [mul_pow] at he
  refine he.trans ?_
  rw [peakRadius,div_right_comm,le_div_iff₀ (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hw.1.2)) hc)]
  apply le_trans _ (show L^2*(rowConstant q (weight θ) (weight φ)/n) ≤ _ from
    (mul_div_assoc _ _ _).symm.le)
  convert mul_le_mul_of_nonneg_left hh (sq_nonneg L) using 1
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
