/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.TimeAfter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single gap scale across the split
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

/-- The critical energy scale and the square-root distance to the split. -/
def gauge (n : ℕ) (s : ℝ) := core n + √|s-critical|

/-- The scale stays bounded throughout the physical interpolation. -/
theorem gauge_le (n : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) : gauge n s ≤ 2 := by
  have hh : |s-critical| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hs.1,critical_single.time.2],by linarith only [hs.2,critical_single.start]⟩
  unfold gauge
  linarith only [core_le_one n,sqrt_le_one.mpr hh]

/-- The scale is no larger than eleven times the local energy scale
whenever the distance is at most one hundred times the squared frequency. -/
theorem gauge_bound (n : ℕ) (ha : 0 ≤ a) (hd : |s-critical| ≤ 100*a^2) :
    gauge n s ≤ 11*level n a := by
  have hh : √|s-critical| ≤ 10*a := by
    apply (sqrt_le_iff).mpr
    exact ⟨by positivity,by linarith only [hd]⟩
  unfold gauge level
  linarith only [hh,le_max_left (core n) a,le_max_right (core n) a]

/-- Comparison of the universal scale to the first-phase frequency. -/
theorem gauge_before (n : ℕ) (h : Single s z) :
    gauge n s ≤ 11*level n (√(stiffness z)) := by
  apply gauge_bound n (sqrt_nonneg _)
  rw [sq_sqrt h.stable]
  exact before_distance h

/-- Comparison of the universal scale to the second-phase separation. -/
theorem gauge_after (n : ℕ) (h : Twin s x y) :
    gauge n s ≤ 11*level n (home y-home x) :=
  gauge_bound n (sub_nonneg.mpr (home_mono h.pos.le h.order)) (after_distance h)

/-- A gap estimate transfers along a fixed-factor comparison. -/
theorem Sharp.weaken (h : Sharp U S D) (ha : 0 < a)
    (he : ∀ᶠ n in U, F n ≤ a*D n) : Sharp U S F := by
  obtain ⟨M,hM,hm⟩ := h
  refine ⟨a*M,mul_pos ha hM,?_⟩
  filter_upwards [he,hm] with n hn ht
  rw [mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left ht ha.le)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
