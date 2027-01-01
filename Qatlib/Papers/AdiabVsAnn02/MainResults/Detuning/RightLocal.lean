/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.RightSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the center estimates to finite rows approaching the right well
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

private theorem continuous_principal (s p : ℝ) : ContinuousAt (principal s p) p := by
  have hz : 10*adjust p p ≠ 0 := by norm_num [adjust]
  have h₁ : ContinuousAt (fun x => s*(curvature p+28/3*(x-p))) p := by fun_prop
  have h₂ : ContinuousAt (fun x => x*(1-p)) p := by fun_prop
  have h₃ : ContinuousAt (fun x => 10*adjust p x) p := by unfold adjust; fun_prop
  have h₄ := h₂.div h₃ hz
  exact h₁.add ((continuousAt_const (y := 2*(1-s)/spread p)).mul
    (((continuousAt_const (y := (1:ℝ))).sub h₄).div_const 10))

/-- Some neighborhood of the second well has strictly positive quadratic coefficient. -/
theorem positive_band (hw : Wells 3 s θ φ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, |u-weight φ| < 2*δ → 0 < principal s (weight φ) u := by
  have hp := principal_positive (rounded hw.crossing) (well_bounds hw).2
  have hh := (continuous_principal s (weight φ)) (lt_mem_nhds hp)
  obtain ⟨d,hd,hh'⟩ := Metric.mem_nhds_iff.mp hh
  exact ⟨d/2,half_pos hd,fun u hu => hh' (Metric.mem_ball.mpr (by
    rw [Real.dist_eq]
    linarith only [hu]))⟩

/-- Along all sequences approaching the right well, the finite discrepancy
converges to its explicitly bounded center coefficient. -/
theorem remainder_limit (s : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hl : l ≤ atTop)
    (hu : Tendsto S l (𝓝 p)) :
    Tendsto (fun n : ℕ => remainder s p (S n) (1/n)) l (𝓝 (remainder s p p 0)) := by
  have hr : 10*adjust p p*adjust p (p-0) ≠ 0 := by norm_num [adjust]
  have ha : Continuous (adjust p) := by unfold adjust; fun_prop
  have hb : Continuous (fun z => 3*gSym 3 z-d1 z) := by unfold gSym d1; fun_prop
  have hc : Continuous (fun z => d2 z-2*gSym 3 z) := by unfold gSym d2; fun_prop
  have hf : Continuous fraction := by unfold fraction; fun_prop
  have hi := mesh hl 1
  have h₁ := ((hb.tendsto p).comp hu).add (hi.mul ((hc.tendsto p).comp hu))
  have h₂ := (hu.mul_const (1-p)).div ((((ha.tendsto p).comp hu).const_mul 10).mul
    ((ha.tendsto (p-0)).comp (hu.sub hi))) hr
  have h₃ := (((hf.tendsto 0).comp hi).const_mul (2*(1-s))).div
    tendsto_const_nhds (spread_pos hp).ne'
  exact (h₁.const_mul s).sub (h₃.mul h₂)

/-- The adjusted comparison is above its target on every sequence of
lattice sites that tends to the right well. -/
theorem local_lower (hw : Wells 3 s θ φ) (hl : l ≤ atTop)
    (hu : Tendsto (fun n => position n (I n)) l (𝓝 (weight φ))) :
    ∀ᶠ n : ℕ in l, factor n*bottom 3 s-1/40/n <
      corrected s (weight φ) (position n (I n)) (1/n) := by
  have hp := (locations hw).2.1
  have h₁ := ((continuous_principal s (weight φ)).tendsto.comp hu).eventually
    (lt_mem_nhds (principal_positive (rounded hw.crossing) (well_bounds hw).2))
  have h₂ := (remainder_limit s hp hl hu).eventually
    (lt_mem_nhds (remainder_lower (rounded hw.crossing) (well_bounds hw).2))
  filter_upwards [h₁,h₂,(eventually_ge_atTop 1000000).filter_mono hl] with n hq hr hn
  have h₀ : 0 < (n:ℝ) := by positivity
  have hh : 1/(n:ℝ) ≤ 1 := (div_le_one h₀).mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have he := corrected_expansion hp hw.2.2.2.2.scaled
    (by unfold position; positivity : 0 ≤ position n (I n)) hh
  rw [fraction_eq] at he
  have hf : 0 < factor n := lt_of_lt_of_le (by norm_num) (Tracking.factor_bounds hn).1
  have hz := mul_nonneg (mul_pos hf hq).le (sq_nonneg (position n (I n)-weight φ))
  rw [hw.2.2.2.2.scaled.value]
  simp only [div_eq_mul_inv,Function.comp_apply] at he hr hz ⊢
  linarith only [he,hz,mul_lt_mul_of_pos_right hr (inv_pos.mpr h₀)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
