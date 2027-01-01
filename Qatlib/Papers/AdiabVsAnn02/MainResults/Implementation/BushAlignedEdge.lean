/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushIntensity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Nondegenerate stiffness throughout the aligned physical window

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

/-- The ratio of squared steps converges at fourth order. -/
theorem step_square : Rate 4 (fun n => stepRatio n^2-1) := by
  have hh : Rate 0 stepRatio := rate_zero (C := 1) (Eventually.of_forall fun n => by
    rw [abs_of_pos (stepRatio_range n).1]
    exact (stepRatio_range n).2)
  exact (step_rate.mul (hh.add (constant_rate 1))).congr
    (Eventually.of_forall fun _ => by ring)

/-- Dividing by the step ratio is eventually harmless. -/
theorem step_floor : ∀ᶠ n in atTop, 1/2 ≤ stepRatio n^2 := by
  have hh := step_square.zero (by decide)
  filter_upwards [hh.eventually (lt_mem_nhds (by norm_num : (-1/2:ℝ) < 0))] with n hn
  linarith only [hn]

/-- The coefficient on every translated physical edge has a positive lower
bound independent of the two grid sizes. -/
theorem aligned_bounds : ∀ᶠ n in atTop, ∀ i, i ≤ n →
    alignedEdge n i ∈ Set.Icc (kineticRate/4) 2 := by
  filter_upwards [aligned_fits,matched_span,step_floor] with n hn hs ht i hi
  have hj : anchor n+i < long n := by omega
  have hh := (hs i hi).trans (edge_mid hj)
  have hu : kineticRate/4 ≤ intensity (long n) (anchor n+i) := by
    rw [intensity]
    linarith only [mul_le_mul_of_nonneg_left hh kinetic_pos.le]
  have hv : 0 ≤ alignedEdge n i := mul_nonneg (stiffness_bounds hj).1 (sq_nonneg _)
  rw [← alignedEdge_eq] at hu
  have hp := stepRatio_range n
  have hx := (intensity_upper hj).trans kinetic_le
  rw [← alignedEdge_eq] at hx
  exact ⟨hu.trans (mul_le_of_le_one_right hv (pow_le_one₀ hp.1.le hp.2)),
    by linarith only [hx,mul_le_mul_of_nonneg_left ht hv]⟩

/-- In physical units the auxiliary kinetic correction remains fourth order. -/
theorem aligned_edge_rate : Spread 4 (fun n i => alignedEdge n i-kineticRate) := by
  have hh := intensity_rate.sub (step_square.spread.left kineticRate)
  refine (hh.ratio (C := 1/2) (G₁ := fun n _ => stepRatio n^2) (by norm_num)
    (step_floor.mono fun _ h _ _ => h)).congr ?_
  filter_upwards with n i _
  rw [← alignedEdge_eq,div_eq_iff (sq_pos_of_pos (stepRatio_range n).1).ne']
  ring

/-- Relative first-order change of the kinetic coefficient. -/
def kineticSlope := kineticTerm/kineticRate

/-- A direct comparison of the physical coefficient to the auxiliary one
including the complete linear variation. -/
theorem NearTime.edge_compare (hs : NearTime S) :
    Spread 2 (fun n i => Oscillator.tension n (S n) i-alignedEdge n i-
      core n*kineticSlope*(aligned n i*alignedEdge n i)) := by
  have hh := aligned_edge_rate.lower (by decide : 2 ≤ 4)
  have hv := ((aligned_error.left kineticRate).add (aligned_bound.mul hh)).left kineticSlope
  have ht := hs.kinetic.sub hh
  refine (ht.sub ((core_rate.spread.mul hv).lower (by decide))).congr ?_
  filter_upwards with n i _
  rw [kineticSlope]
  have hp := kinetic_pos
  field_simp
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
