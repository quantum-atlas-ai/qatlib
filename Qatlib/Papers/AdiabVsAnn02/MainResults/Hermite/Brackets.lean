/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Secant
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rational enclosures of the algebraic oscillator parameters
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

open Bifurcation
namespace NumberData

/-- Common integer denominator for coefficient certificates. -/
def den : ℤ := 1000000000000

/-- Lower rational approximation of the critical cotangent. -/
def lo : ℝ := 0.48586827175664567

/-- Upper rational approximation of the critical cotangent. -/
def hi : ℝ := 0.48586827175664568

/-- The exact critical parameter lies inside the stated rational interval. -/
theorem bracket : rootAtSplit ∈ Set.Icc lo hi := by
  have hp := root_pos
  have hh : 0 < hi := by norm_num [hi]
  constructor
  · by_contra! h
    have ht : lo^4+4*lo^2 < 1 := by norm_num [lo]
    linarith only [algebraic,ht,pow_le_pow_left₀ hp.le h.le 2,pow_le_pow_left₀ hp.le h.le 4]
  by_contra! h
  have ht : 1 < hi^4+4*hi^2 := by norm_num [hi]
  linarith only [algebraic,ht,pow_le_pow_left₀ hh.le h.le 2,pow_le_pow_left₀ hh.le h.le 4]

private theorem between {a b c d e f x y : ℝ} (hp : 0 < d)
    (ha : a ∈ Set.Icc b c) (hd : d ∈ Set.Icc e f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x*f ≤ b) (hu : c ≤ y*e) : a/d ∈ Set.Icc x y :=
  ⟨(le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hd.2 hx).trans (hl.trans ha.1)),
    (div_le_iff₀ hp).mpr (ha.2.trans (hu.trans (mul_le_mul_of_nonneg_left hd.1 hy)))⟩

/-- Certified enclosure of the limiting kinetic coefficient. -/
theorem kinetic_bounds :
    kineticRate ∈ Set.Icc ((38413742150:ℝ)/den) ((38413742151:ℝ)/den) := by
  have hp := root_pos
  have hl : 0 < lo := by norm_num [lo]
  have hlo := bracket.1
  have hhi := bracket.2
  have hh := hp.trans_le hhi
  rw [kinetic_formula]
  apply between (b := lo^2) (c := hi^2) (e := 2*(lo+2)*(1+lo^2))
    (f := 2*(hi+2)*(1+hi^2)) (by positivity)
  · constructor <;> gcongr
  · constructor <;> gcongr
  all_goals norm_num [lo,hi,den]

/-- Certified enclosure of the fourth-power coefficient. -/
theorem fourth_bounds :
    fourthPower ∈ Set.Icc ((1704059714518:ℝ)/den) ((1704059714519:ℝ)/den) := by
  have hp := root_pos
  have hl : 0 < lo := by norm_num [lo]
  have hlo := bracket.1
  have hhi := bracket.2
  rw [fourth_formula]
  apply between (b := (1+lo^2)^6) (c := (1+hi^2)^6)
    (e := 64*lo^6*(lo+2)) (f := 64*hi^6*(hi+2)) (by positivity)
  · constructor <;> gcongr
  · constructor <;> gcongr
  all_goals norm_num [lo,hi,den]

/-- Certified enclosure of the magnitude of the linear tilt. -/
theorem bias_bounds :
    bias ∈ Set.Icc ((1206821791035:ℝ)/den) ((1206821791036:ℝ)/den) := by
  have hp := root_pos
  have hl : 0 < lo := by norm_num [lo]
  have hlo := bracket.1
  have hhi := bracket.2
  have hh := hp.trans_le hhi
  rw [bias,first_formula,neg_div,neg_neg]
  apply between (b := 24*lo^2) (c := 24*hi^2)
    (e := (lo+2)*(1+lo^2)^3) (f := (hi+2)*(1+hi^2)^3) (by positivity)
  · constructor <;> gcongr
  · constructor <;> gcongr
  all_goals norm_num [lo,hi,den]

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
