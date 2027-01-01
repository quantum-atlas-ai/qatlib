/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Excursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The number of layers in the end-region fluctuation window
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

/-- Diverging integer interval length is exactly a difference of squared
square-root coordinates. -/
theorem length_product (hi : i ≤ n) (hj : j ≤ n) :
    (j:ℝ)-i = √(N n)*(√(pos n i)-√(pos n j))*
      (√(N n)*√(pos n i)+√(N n)*√(pos n j)) := by
  rw [← mul_add,← mul_assoc, mul_right_comm (√(N n)),mul_self_sqrt (size_pos n).le,
    mul_assoc,mul_comm (√(pos n i)-√(pos n j)),← sq_sub_sq,sq_sqrt (pos_range hi).1.le,
    sq_sqrt (pos_range hj).1.le,grid_difference]

/-- Each low position is close to zero even at intermediate indices. -/
theorem Boundary.center_zero (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) :
    Tendsto (fun n => pos n (P n)) U (𝓝 0) := by
  apply squeeze_zero' _ _ (g.position h.left)
  · exact h.valid.mono fun _ e => (pos_range e).1.le
  exact h.inside.mono fun n e => pos_antitone n e.1.le

/-- In a bounded-thickness window, low layers have bounded square-root coordinates. -/
theorem Boundary.thin (g : Boundary U S X₀ Y₀ X) (hi : Low U S X I)
    (ht : Limited U (thickness S)) :
    Limited U (fun n => √(N n)*√(pos n (I n))) := by
  have hc := (tendsto_const_nhds (x := 1) |>.sub (g.position hi)).sqrt
  apply ((g.confined hi).add ((ht.mul (limited g.ratio)).mul (limited hc))).congr
  filter_upwards [g.pair] with n hn
  have he : thickness S n*(X₀ n/(1-S n)) = √(N n)*X₀ n := by
    rw [thickness,mul_comm (1-S n),mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr hn.stop).ne']
  rw [he,excursion,dev]
  ring

/-- A sequence of low layers separated by an unbounded number of steps
forces the physical boundary thickness to diverge. -/
theorem Boundary.thick (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) :
    Tendsto (thickness S) U atTop := by
  apply unlimited_pos
  · exact g.pair.mono fun _ e => mul_nonneg (sub_nonneg.mpr e.stop.le) (sqrt_nonneg _)
  intro ht
  have hh := (g.separation h).mul ((g.thin h.left ht).add (g.thin h.right ht))
  have he : Limited U (fun n => (J n:ℝ)-I n) := by
    apply hh.congr
    exact (h.left.and h.right).mono fun _ e => (length_product e.1.1 e.2.1).symm
  obtain ⟨r,hr⟩ := he
  obtain ⟨n,hn,hg⟩ := (hr.and (h.length.eventually (eventually_gt_atTop r))).exists
  exact hg.not_ge ((le_abs_self _).trans hn)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
