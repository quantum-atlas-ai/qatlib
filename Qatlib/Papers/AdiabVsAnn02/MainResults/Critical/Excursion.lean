/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.BoundaryCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Monotone comparison in the square-root variable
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

/-- Both low layers have uniformly bounded excursions in the square-root scale. -/
theorem Boundary.confined (g : Boundary U S X₀ Y₀ X) (hi : Low U S X I) :
    Limited U (excursion X₀ I) := by
  have he := hi.unscaled (A := origin X₀) g.setup
    ((g.pair.and g.setup.modes).mono fun _ e => e.1.trial e.2)
  have hh := g.coefficient (g.position hi)
  apply limited_of_sq
  refine ⟨320,?_⟩
  filter_upwards [he,g.setup.field.eventually (eventually_ge_atTop 64),
    g.ratio.eventually (gt_mem_nhds one_lt_two),
    hh.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2)),g.pair,hi] with n hn hN hx hk hv hl
  rw [abs_of_nonneg (sq_nonneg _),excursion,mul_pow,sq_sqrt (size_pos n).le]
  exact hv.excursion_bound (Set.Ioo_subset_Icc_self (pos_range hl.1)) hN hx hk.le hn.2

/-- The signed displacement dominates the change of square root on ordered layers. -/
theorem dev_order (hx : 0 ≤ x) (hu : u ≤ v) :
    √v-√u ≤ dev v x-dev u x := by
  have hh := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub_left hu 1)) hx
  unfold dev
  linarith only [hh]

/-- Monotonicity of the scaled displacement. -/
theorem excursion_order (hx : 0 ≤ X₀ n) (h : I n ≤ J n) :
    excursion X₀ J n ≤ excursion X₀ I n := by
  have he := pos_antitone n h
  exact mul_le_mul_of_nonneg_left
    (sub_nonneg.mp ((sub_nonneg.mpr (sqrt_le_sqrt he)).trans (dev_order hx he))) (sqrt_nonneg _)

/-- A middle layer between the two low endpoints has the same bounded
square-root fluctuation. -/
theorem Boundary.middle (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) :
    Limited U (excursion X₀ P) := by
  obtain ⟨r,hr⟩ := g.confined h.left
  obtain ⟨t,ht⟩ := g.confined h.right
  refine ⟨max t r,?_⟩
  filter_upwards [hr,ht,h.inside,g.pair] with n h₁ h₂ hh hv
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
    ((abs_le.mp h₂).1.trans (excursion_order hv.pos.le hh.2.le)),
    (excursion_order hv.pos.le hh.1.le).trans ((abs_le.mp h₁).2.trans (le_max_right _ _))⟩

/-- The scaled square-root separation of the endpoints stays bounded. -/
theorem Boundary.separation (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) :
    Limited U (fun n => √(N n)*(√(pos n (I n))-√(pos n (J n)))) := by
  apply ((g.confined h.left).sub (g.confined h.right)).le
  filter_upwards [h.inside,g.pair] with n hh hv
  have he := pos_antitone n (hh.1.trans hh.2).le
  rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (sqrt_le_sqrt he)))]
  exact (mul_le_mul_of_nonneg_left (dev_order hv.pos.le he) (sqrt_nonneg (N n))).trans_eq
    (mul_sub _ _ _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
