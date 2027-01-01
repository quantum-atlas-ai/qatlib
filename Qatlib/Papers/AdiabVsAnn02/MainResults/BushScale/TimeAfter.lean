/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.TimeBefore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic parameter distance after the bifurcation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- The asymmetry of the cotangents is measured by the drop in their product. -/
theorem product_drop (h : Twin s x y) :
    (4+rootAtSplit^2+x*y)*(rootAtSplit^2-x*y) = (y-x)^2 := by
  have hp := critical_stiffness
  unfold stiffness at hp
  linarith only [hp,h.circle]

/-- The product is maximal and the sum minimal at the bifurcation. -/
theorem order_split (h : Twin s x y) :
    0 ≤ rootAtSplit^2-x*y ∧ 0 ≤ x+y-2*rootAtSplit ∧
      x+y-2*rootAtSplit ≤ 2*(rootAtSplit^2-x*y) := by
  have hx := h.pos
  have hy := hx.trans_le h.order
  have hp := root_pos
  have hv : 0 ≤ rootAtSplit^2-x*y := nonneg_of_mul_nonneg_right
    ((product_drop h).symm ▸ sq_nonneg (y-x)) (by positivity)
  have he : (x+y+2*rootAtSplit)*(x+y-2*rootAtSplit) =
      (rootAtSplit^2+x*y)*(rootAtSplit^2-x*y) := by
    have hh := critical_stiffness
    unfold stiffness at hh
    linarith only [h.circle,hh]
  have hu : 0 ≤ x+y-2*rootAtSplit :=
    nonneg_of_mul_nonneg_right (he.symm ▸ mul_nonneg (by positivity) hv) (by positivity)
  refine ⟨hv,hu,?_⟩
  have ha : 1 ≤ x+y+2*rootAtSplit := by linarith only [h.bounds.2.1,root_bracket.1]
  have hb : rootAtSplit^2+x*y ≤ 2 := by
    linarith only [pow_le_one₀ hp.le critical_single.top (n := 2),h.bounds.1]
  linarith only [he,le_mul_of_one_le_left hu ha,mul_le_mul_of_nonneg_right hb hv]

/-- The path parameter changes at most quadratically with the half-angle split. -/
theorem split_time_distance (h : Twin s x y) : s-critical ≤ (y-x)^2 := by
  have hv := order_split h
  have hp := mul_pos h.pos (h.pos.trans_le h.order)
  have he : (2+rootAtSplit)*(x+y+x*y)*(s-critical) =
      rootAtSplit*(x+y-2*rootAtSplit)+2*(rootAtSplit^2-x*y) := by
    linarith only [h.equation,congrArg (fun t => rootAtSplit*t) h.equation,
      congrArg (fun t => (x+y+x*y)*t) split_time]
  have hh : 1 ≤ (2+rootAtSplit)*(x+y+x*y) := by
    linarith only [h.bounds.2.1,hp,mul_pos root_pos (add_pos (add_pos h.pos
      (h.pos.trans_le h.order)) hp)]
  have ht := le_mul_of_one_le_left (sub_nonneg.mpr h.start) hh
  have hu := mul_le_of_le_one_left hv.2.1 critical_single.top
  have hl : 4 ≤ 4+rootAtSplit^2+x*y := by linarith only [sq_nonneg rootAtSplit,hp]
  linarith only [ht,he,hu,hv.2.2,mul_le_mul_of_nonneg_right hl hv.1,product_drop h]

/-- Physical separation controls the difference of the two cotangents. -/
theorem home_distance (h : Twin s x y) : y-x ≤ 5*(home y-home x) := by
  have hx := h.pos
  have hy := hx.trans_le h.order
  have he : (home y-home x)*((1+x^2)*(1+y^2)) = (y-x)*(x+y) := by
    unfold home
    field_simp
    ring
  have hh : (1+x^2)*(1+y^2) ≤ 4 := by
    linarith only [h.circle,mul_pos hx hy]
  have hx' := mul_le_mul_of_nonneg_right h.bounds.2.1 (sub_nonneg.mpr h.order)
  linarith only [he,hx',mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (home_mono hx.le h.order)),
    h.order]

/-- Uniform physical parameter distance estimate in the second phase. -/
theorem after_distance (h : Twin s x y) : |s-critical| ≤ 100*(home y-home x)^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr h.start)]
  linarith only [split_time_distance h,pow_le_pow_left₀ (sub_nonneg.mpr h.order)
    (home_distance h) 2,sq_nonneg (home y-home x)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
