/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.ScaleLimits
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer windows on a diverging number of physical layers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- Integer radius of the quartic trial interval. -/
def radius (n : ℕ) (d : ℝ) := ⌊N n*width n d⌋₊

/-- Integer layer nearest the prescribed physical center, taking the larger index at a tie. -/
def center (n : ℕ) (a : ℝ) := ⌊N n*(1-a)⌋₊

/-- Physical displacement measured in units of the trial width. -/
def scaled (n : ℕ) (d a u : ℝ) := (u-a)/width n d

/-- The trial width dominates the grid spacing. -/
theorem Scale.many (h : Scale U D) :
    Tendsto (fun n => N n*width n (D n)) U atTop := by
  apply from_inverse
  · exact h.positive.mono fun n hd => mul_pos (size_pos n) (width_pos n hd)
  apply (((fixed U 5).mul h.bound).vanish h.narrow).congr'
  filter_upwards [h.positive] with n hd
  rw [eq_div_iff (mul_pos (size_pos n) (width_pos n hd)).ne']
  linarith only [width_identity n hd]

/-- Integer rounding changes the trial radius by a vanishing relative amount. -/
theorem Scale.rounded (h : Scale U D) :
    Tendsto (fun n => (radius n (D n):ℝ)/(N n*width n (D n))) U (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp h.many

/-- The integer radii themselves diverge. -/
theorem Scale.radii (h : Scale U D) : Tendsto (fun n => radius n (D n)) U atTop :=
  tendsto_nat_floor_atTop.comp h.many

/-- The rounded radii are eventually strictly positive. -/
theorem Scale.radius_pos (h : Scale U D) : ∀ᶠ n in U, 0 < radius n (D n) :=
  h.radii.eventually (eventually_gt_atTop 0)

/-- The integer radius occupies a vanishing fraction of the full grid. -/
theorem Scale.fraction (h : Scale U D) :
    Tendsto (fun n => (radius n (D n):ℝ)/N n) U (𝓝 0) := by
  apply ((limited h.rounded).vanish h.narrow).congr'
  filter_upwards [h.positive] with n hd
  have hw := width_pos n hd
  have hn := size_pos n
  field_simp

/-- The reciprocal mesh in the rescaled interval tends to zero. -/
theorem Scale.step (h : Scale U D) :
    Tendsto (fun n => (1:ℝ)/radius n (D n)) U (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp h.radii)

/-- The first-difference error has an additional vanishing factor at
the chosen energy scale. -/
theorem Scale.odd (h : Scale U D) :
    Tendsto (fun n => (1:ℝ)/radius n (D n)/D n) U (𝓝 0) := by
  have ht := ((fixed U 5).div h.rounded zero_lt_one).vanish h.narrow
  apply ht.congr'
  filter_upwards [h.positive,h.radius_pos] with n hd hr
  have hw := width_pos n hd
  have hn := size_pos n
  field_simp
  linarith only [width_identity n hd]

/-- The second-difference prefactor tends to five exactly. -/
theorem Scale.even (h : Scale U D) :
    Tendsto (fun n => N n*((1:ℝ)/radius n (D n))^2/D n) U (𝓝 5) := by
  have ht := (tendsto_const_nhds (x := (5:ℝ))).div (h.rounded.pow 2) (by norm_num)
  rw [one_pow,div_one] at ht
  apply ht.congr'
  filter_upwards [h.positive,h.radius_pos] with n hd hr
  rw [Pi.div_apply]
  have hw := width_pos n hd
  have hn := size_pos n
  field_simp
  linarith only [width_identity n hd]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
