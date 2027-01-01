/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.GridScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Kinetic terms in units of the squared boundary thickness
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

/-- The kinetic scale is unbounded on any growing interval of low layers. -/
theorem Boundary.kinetic_top (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) :
    Tendsto (fun n => thickness S n^2) U atTop := by
  simpa only [sq] using (g.thick h).atTop_mul_atTop₀ (g.thick h)

/-- Field divided by span is bounded even though both factors vanish. -/
theorem Boundary.field_span (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) :
    Limited U (fun n => (1-S n)/span (pos n (P n))) := by
  apply ((fixed U 1).div (g.span_scale h) zero_lt_one).congr
  filter_upwards with n
  rw [div_div_eq_mul_div,one_mul]

/-- The curvature correction vanishes along the whole low interval. -/
theorem Boundary.curve (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) :
    Tendsto (fun n => curvature n (S n) (pos n (P n))) U (𝓝 0) := by
  apply (((g.field_span h).pow 3).div_top (g.kinetic_top h)).congr'
  filter_upwards [g.pair,h.valid] with n hn hp
  have hc := sub_pos.mpr hn.stop
  have hr := span_pos (pos_range hp)
  have hx := size_pos n
  rw [thickness_sq,curvature]
  field_simp

/-- The directed kinetic link has limiting strength one half after
division by the squared width. -/
theorem Boundary.link (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) (C : ℕ → Fin 2) :
    Tendsto (fun n => leftHop n (P n) (S n) (C n)/thickness S n^2) U (𝓝 (1/2)) := by
  apply g.setup.left_limit h.valid (limited (g.curve h)) (g.field_span h) C (g.kinetic_top h)
  apply (g.span_scale h).congr'
  filter_upwards [g.pair] with n hn
  have hc := sub_pos.mpr hn.stop
  have hx := size_pos n
  rw [Critical.middle,thickness_sq]
  field_simp

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
