/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Chain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Asymptotics along moving sites on the auxiliary spin
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Auxiliary radii diverge with the number of sites. -/
theorem radius_top (hU : (U : Filter ℕ) ≤ atTop) : Tendsto radius U atTop :=
  tendsto_sqrt_atTop.comp (size_top hU)

/-- The spacing vanishes for each fixed width. -/
theorem spacing_zero (hU : (U : Filter ℕ) ≤ atTop) (σ : ℝ) :
    Tendsto (fun n => spacing n σ) U (𝓝 0) :=
  tendsto_const_nhds.div_atTop (radius_top hU)

/-- Every bounded interval eventually lies within the mesh endpoints. -/
theorem ends (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ) (a b : ℝ) :
    ∀ᶠ n in U, location n σ 0 < a ∧ b < location n σ n := by
  have ht := (radius_top hU).const_mul_atTop hs
  have hv : Tendsto (fun n => σ/radius n) U (𝓝 0) :=
    tendsto_const_nhds.div_atTop (radius_top hU)
  filter_upwards [ht.eventually (eventually_gt_atTop (max (-a) b+1)),
    hv.eventually (gt_mem_nhds zero_lt_one)] with n hn hh
  have hp := radius_pos n
  have he : (n:ℝ)/radius n = radius n-1/radius n := by
    field_simp
    rw [radius_sq,N]
    ring
  simp only [location,node,Nat.cast_zero,mul_zero,zero_sub,neg_div,
    show 2*(n:ℝ)-n = n by ring,he,mul_neg,mul_sub,mul_one_div]
  change max (-a) b+1 < σ*radius n at hn
  constructor <;> linarith only [hn,hh,le_max_left (-a) b,le_max_right (-a) b]

/-- Undo the width in a convergent oscillator coordinate. -/
theorem nodes (hs : 0 < σ) (hx : Tendsto (fun n => location n σ (I n)) U (𝓝 x)) :
    Tendsto (fun n => node n (I n)) U (𝓝 (x/σ)) :=
  (hx.div_const σ).congr' (Eventually.of_forall fun _ => mul_div_cancel_left₀ _ hs.ne')

/-- A bounded oscillator coordinate is necessarily central in the physical spin. -/
theorem central (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ)
    (hx : Tendsto (fun n => location n σ (I n)) U (𝓝 x)) :
    Tendsto (fun n => pos n (I n)) U (𝓝 (1/2)) := by
  have ht := (((nodes hs hx).div_atTop (radius_top hU)).const_sub 1).div_const 2
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change (1-node n (I n)/radius n)/2 = _
  rw [midpoint,mul_div_cancel_left₀ _ (radius_pos _).ne']
  ring

/-- At every site the finite correction times the size is bounded
by a quartic in the position and a reciprocal span term. -/
theorem error_bound (hn : 1 ≤ n) (hi : i ≤ n) :
    error n i*N n ≤ node n i^4/2+2/span (pos n i)^3 := by
  have hu := Set.Ioo_subset_Icc_self (pos_range hi)
  have hp := size_pos n
  have hs := span_pos (pos_range hi)
  have hh : N n*(1-2*span (pos n i)) ≤ node n i^2 := by
    rw [midpoint,mul_pow,radius_sq]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [span_sq hu,mul_nonneg hs.le
      (show 0 ≤ 1-2*span (pos n i) by linarith only [span_le hu])]
  have ht := pow_le_pow_left₀ (mul_nonneg hp.le
    (show 0 ≤ 1-2*span (pos n i) by linarith only [span_le hu])) hh 2
  have hv : 2*Critical.deficit n i*N n ≤ 2/span (pos n i)^3 := by
    rw [le_div_iff₀ (by positivity : 0 < span (pos n i)^3)]
    linarith only [(deficit_small hn hi).2]
  rw [error]
  linarith only [ht,hv]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
