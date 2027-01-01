/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Thickness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Limiting span and physical length near the terminal boundary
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
open Bifurcation

/-- The square-root coordinate of a bounded fluctuation is asymptotic to
the small transverse coefficient in a growing window. -/
theorem Boundary.root_scale (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P)
    (hz : Tendsto (fun n => pos n (K n)) U (𝓝 0)) (hk : Limited U (excursion X₀ K)) :
    Tendsto (fun n => √(pos n (K n))/(1-S n)) U (𝓝 1) := by
  have hc := ((tendsto_const_nhds (x := 1)).sub hz).sqrt
  have he := (hk.div_top (g.thick h)).add (g.ratio.mul hc)
  rw [sub_zero,sqrt_one,mul_one,zero_add] at he
  apply he.congr'
  filter_upwards [g.pair] with n hn
  have hr := sqrt_pos.mpr (size_pos n)
  have hp := sub_pos.mpr hn.stop
  rw [excursion,thickness,dev]
  field_simp
  ring

/-- The middle-layer transverse span is asymptotic to the single-spin field. -/
theorem Boundary.span_scale (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) :
    Tendsto (fun n => span (pos n (P n))/(1-S n)) U (𝓝 1) := by
  have hz := g.center_zero h
  have hc := ((tendsto_const_nhds (x := 1)).sub hz).sqrt
  have he := (g.root_scale h hz (g.middle h)).mul hc
  rw [sub_zero,sqrt_one,mul_one] at he
  apply he.congr'
  filter_upwards [h.valid] with n hn
  rw [span,sqrt_mul (pos_range hn).1.le,div_mul_eq_mul_div]

/-- The separation between the two physical low layers is at most a bounded
multiple of the boundary thickness. -/
theorem Boundary.length_scale (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) :
    Limited U (fun n => ((J n:ℝ)-I n)/thickness S n) := by
  have hi := g.root_scale h (g.position h.left) (g.confined h.left)
  have hj := g.root_scale h (g.position h.right) (g.confined h.right)
  apply ((g.separation h).mul (limited (hi.add hj))).congr
  filter_upwards [h.left,h.right,g.pair] with n h₁ h₂ hn
  have hp := sub_pos.mpr hn.stop
  have hr := sqrt_pos.mpr (size_pos n)
  rw [length_product h₁.1 h₂.1,thickness]
  field_simp

/-- Exact square of the boundary thickness. -/
theorem thickness_sq (S : ℕ → ℝ) (n : ℕ) :
    thickness S n^2 = N n*(1-S n)^2 := by
  rw [thickness,mul_pow,sq_sqrt (size_pos n).le,mul_comm]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
