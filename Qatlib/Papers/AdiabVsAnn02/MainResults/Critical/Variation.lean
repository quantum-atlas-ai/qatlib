/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stability of the order-one preference across nearby layers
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
open Bifurcation
variable {x : ℝ}

/-- The bias is a normalized component of the local field. -/
theorem bias_bound (hs : s < 1) (u : ℝ) : |bias s u| ≤ 1 := by
  have hd := (sub_pos.mpr hs).trans_le (radial_lower s u)
  rw [bias,abs_div,abs_of_pos hd,div_le_one hd]
  exact (radial_strict hs u).le

/-- Global bound for the order-one term on all physical positions. -/
theorem shift_bound (hs : s ∈ Set.Ico (0:ℝ) 1) (hu : 0 ≤ u) :
    shift s u ∈ Set.Icc (-1:ℝ) 1 := by
  have hd := (sub_pos.mpr hs.2).trans_le (radial_lower s u)
  have he : 0 ≤ bias s u := div_nonneg (mul_nonneg hs.1 hu) hd.le
  have hh := (le_abs_self _).trans (bias_bound hs.2 u)
  unfold shift
  exact ⟨by linarith only [hs.1,mul_nonneg hs.1 he],
    by linarith only [hs.2,mul_le_of_le_one_right hs.1 hh]⟩

/-- The change in bias is small when measured against the local splitting. -/
theorem bias_lip (hs : s ∈ Set.Ico (0:ℝ) 1) (u v : ℝ) :
    (1-s)*|bias s v-bias s u| ≤ 2*|v-u| := by
  have he (w : ℝ) : radial s w*bias s w = s*w :=
    mul_div_cancel₀ _ ((sub_pos.mpr hs.2).trans_le (radial_lower s w)).ne'
  have ht : radial s v*(bias s v-bias s u) =
      s*(v-u)-(radial s v-radial s u)*bias s u := by linarith only [he u,he v]
  apply (mul_le_mul_of_nonneg_right (radial_lower s v) (abs_nonneg _)).trans
  rw [← abs_of_pos ((sub_pos.mpr hs.2).trans_le (radial_lower s v)),← abs_mul,ht]
  apply (abs_sub _ _).trans
  rw [abs_mul (radial s v-radial s u)]
  have hh := (mul_le_of_le_one_right (abs_nonneg _) (bias_bound hs.2 u)).trans (radial_lip hs.2 u v)
  have hp : |s*(v-u)| ≤ |v-u| := by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2.le
  linarith only [hh,hp]

/-- Lipschitz control of the finite splitting away from the terminal time. -/
theorem shift_lip (hs : s ∈ Set.Ico (0:ℝ) 1) (u v : ℝ) :
    |shift s v-shift s u| ≤ 2/(1-s)*|v-u| := by
  have hc := sub_pos.mpr hs.2
  have ht : shift s v-shift s u = 3*s/4*(bias s v-bias s u) := by unfold shift;ring
  rw [ht,abs_mul,abs_of_nonneg (by have := hs.1;positivity : 0 ≤ 3*s/4)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hs.2] : 3*s/4 ≤ 1)).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
  exact bias_lip hs u v

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
