/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMatchGrid
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All physical sites stay in the central region of the longer spin

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}

/-- The dimensionless auxiliary-spin node at a matched index. -/
def matchedNode (n i : ℕ) := Hermite.node (long n) (anchor n+i)

/-- Node growth in physical coordinates is at most polynomial. -/
theorem node_bound : Spread 0 matchedNode := by
  refine ((aligned_bound.sub (const_spread pivot)).right width⁻¹).congr ?_
  filter_upwards with n i _
  rw [aligned,site,add_sub_cancel_right,Hermite.location,matchedNode]
  have hp := width_pos
  field_simp

/-- A uniform estimate independent of the location of the physical site. -/
theorem aligned_cap : ∀ᶠ n in atTop, ∀ i, i ≤ n → core n* |aligned n i| ≤ 2 := by
  filter_upwards [aligned_close] with n hn i hi
  have ht := (abs_sub_abs_le_abs_sub (aligned n i) (point n i)).trans (hn i hi)
  linarith only [mul_le_mul_of_nonneg_left ht (core_pos n).le,core_le_one n,point_cap hi]

/-- Even the two extreme physical nodes are central on the larger spin. -/
theorem matched_central : ∀ᶠ n in atTop, ∀ i, i ≤ n →
    |matchedNode n i| ≤ Hermite.radius (long n)/4 := by
  have hw := width_pos
  have hh : (0:ℝ) < width^2/6 := by positivity
  filter_upwards [aligned_cap,core_limit.eventually (gt_mem_nhds hh)] with n hn hd i hi
  have he : width*matchedNode n i = aligned n i-pivot := by
    rw [aligned,site,add_sub_cancel_right,Hermite.location,matchedNode]
  have ht : width* |matchedNode n i| ≤ |aligned n i|+1 := by
    rw [← abs_of_pos hw,← abs_mul,he]
    exact (abs_sub _ _).trans (add_le_add le_rfl (by norm_num [pivot]))
  have hv : core n*(width* |matchedNode n i|) ≤ 3 := by
    linarith only [mul_le_mul_of_nonneg_left ht (core_pos n).le,hn i hi,core_le_one n]
  have hr := ratio_floor n
  unfold spanRatio Oscillator.mesh at hr
  apply le_of_mul_le_mul_left _ (mul_pos hw (sq_pos_of_pos (core_pos n)))
  linarith only [mul_le_mul_of_nonneg_left hv (core_pos n).le,
    mul_le_mul_of_nonneg_left hr hw.le,hd]

/-- Uniform avoidance of the two singular endpoints of the auxiliary spin. -/
theorem matched_span : ∀ᶠ n in atTop, ∀ i, i ≤ n →
    1/4 ≤ Critical.span (pos (long n) (anchor n+i)) := by
  filter_upwards [matched_central] with n hn i hi
  have ht := hn i hi
  rw [matchedNode,Hermite.midpoint,abs_mul,abs_of_pos (radius_pos _)] at ht
  have hu := radius_pos (long n)
  rw [div_eq_mul_one_div] at ht
  obtain ⟨hl,hr⟩ := abs_le.mp (le_of_mul_le_mul_left ht hu)
  exact buffer (by norm_num) ⟨by linarith only [hr],by linarith only [hl]⟩

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
