/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.PhysicalTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Limits of the physical field and of the preferred root direction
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

open StrongField (coupling localCost coupling_nonneg form edge_half)
variable {x y c : ℝ} {f v : Site n → ℝ} {z₀ : Fin (n+1)}
  {A B D E F G H : ℕ → ℝ}

/-- The square root of the total system size diverges. -/
theorem size_sqrt_top : Tendsto (fun n => √(N n)) atTop atTop := by
  apply tendsto_sqrt_atTop.comp
  exact tendsto_atTop_mono
    (show ∀ n : ℕ, (n:ℝ) ≤ N n from fun _ => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop (R := ℝ))

/-- A finite limit for the scaled root field forces the width to zero. -/
theorem bounded_scale (ht : Tendsto (fun n => driverScale n (S n)) atTop (𝓝 a)) :
    Tendsto (fun n => residual n (S n)) atTop (𝓝 0) := by
  apply (ht.div_atTop size_sqrt_top).congr'
  refine Eventually.of_forall fun n => (div_eq_iff (sqrt_pos.mpr (size_pos n)).ne').mpr ?_
  change driverScale n (S n) = residual n (S n)*√(N n)
  rw [driverScale,residual,mul_assoc,← sq,sq_sqrt (size_pos n).le]

/-- A narrowing ordinary-spin distribution occurs here at times tending to one. -/
theorem time_end (hd : Tendsto (fun n => residual n (S n)) atTop (𝓝 0)) :
    Tendsto S atTop (𝓝 1) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (hd.div_atTop size_sqrt_top)
  rw [sub_zero] at hh
  apply hh.congr'
  refine Eventually.of_forall fun n => ?_
  change 1-residual n (S n)/√(N n) = S n
  rw [residual,mul_div_cancel_right₀ _ (sqrt_pos.mpr (size_pos n)).ne',sub_sub_cancel]

/-- For a bounded scaled root field the amplitude ratio has a finite
limit depending only on that scaled value. -/
theorem ratio_bounded (ht : Tendsto (fun n => driverScale n (S n)) atTop (𝓝 a)) :
    Tendsto (fun n => turnRatio (S n) (driverScale n (S n))) atTop (𝓝 (turnRatio 1 a)) := by
  have h := time_end (bounded_scale ht)
  exact ht.div (h.add (((h.pow 2).add (ht.pow 2)).sqrt)) (by
    change 1+pairGap 1 a ≠ 0
    linarith only [longitudinal_le 1 a])

/-- Before the finite rotation, a large root field favors the equal
superposition even if the ordinary register is already localized. -/
theorem turn_ratio_one (hs : s ∈ Set.Icc (1/2:ℝ) 1) (ht : 0 < t) :
    |turnRatio s t-1| ≤ 2/t := by
  have hp : 0 < s := by linarith only [hs.1]
  have hh : pairGap s t ≤ s+t := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [mul_pos hp ht]⟩
  have hr := turn_bounds hp ht.le
  rw [abs_of_nonpos (sub_nonpos.mpr hr.2),neg_sub,le_div_iff₀ ht]
  have he := (turn_equations hp t).1
  linarith only [mul_le_mul_of_nonneg_right hh hr.1,he,
    mul_le_of_le_one_right hp.le hr.2,hs.2]

/-- Uniform limiting orientation throughout the intermediate window. -/
theorem ratio_large (hs : ∀ᶠ n in atTop, S n ∈ Set.Icc (1/2:ℝ) 1)
    (ht : Tendsto (fun n => driverScale n (S n)) atTop atTop) :
    Tendsto (fun n => turnRatio (S n) (driverScale n (S n))) atTop (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop ht)
  filter_upwards [hs,ht.eventually (eventually_gt_atTop 0)] with n hn hh
  rw [Real.dist_eq]
  exact turn_ratio_one hn hh

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
