/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Prices
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Demand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform comparison of all pilot costs with the floor-based scale
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open BHMTTh17

variable {N M k : ℕ}

variable {t : ℕ} {ε : ℝ}

theorem target_nonneg (N t : ℕ) (hε : 0 < ε) : 0 ≤ target N t ε := by
  have hp := (threshold_pos ε t).trans_le (tolerance_bounds t hε).1
  unfold target demand
  positivity

theorem low_target (N t : ℕ) (hε : 0 < ε) (h : ε*t < 1) :
    target N t ε = sqrt N + sqrt ((t:ℝ)*(N-t:ℝ)) := by
  rw [target, nextApproxCountPrecision_eq_one (by positivity) h, demand, div_one, div_one]

theorem exact_cost_scale (N : ℕ) (hN : 0 < N) (ht : t ≤ N)
    (hε : 0 < ε) (h : ε*t < 1) :
    sqrt N ≤ target N t ε ∧ exactCountRough N t ≤ 2 * target N t ε := by
  rw [low_target _ _ hε h]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hv : 0 ≤ (N:ℝ) - t := sub_nonneg.mpr (by exact_mod_cast ht)
  have hx := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have hy := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hv)
  refine ⟨le_add_of_nonneg_right (Real.sqrt_nonneg _), ?_⟩
  unfold exactCountRough
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hz : 0 ≤ sqrt N * sqrt ((t:ℝ)*(N-t:ℝ)) := by positivity
  nlinarith only [hx,hy,hz,hn,sq_nonneg (sqrt ((t:ℝ)*(N-t:ℝ)))]

theorem pilot_bound (N t : ℕ) (hε : 0 < ε) (hu : ε ≤ 1) :
    pilotScale N t ≤ 2 * target N t ε := by
  apply le_trans _ (compare_size N t hε).2
  unfold demand
  apply le_add_of_le_of_nonneg _ (div_nonneg (Real.sqrt_nonneg _) (threshold_pos ε t).le)
  by_cases h : t = 0
  · simp [h,pilotScale,tolerance]
  · rw [pilotScale,ite_eq_right h]
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left (by positivity) (threshold_pos ε t)
    exact max_le (by exact_mod_cast Nat.pos_of_ne_zero h)
      (mul_le_of_le_one_left (by positivity) hu)

theorem inverse_cost (hN : 0 < N) (ht : t ≤ N) (he : 1 / (3*(N:ℝ)) < ε)
    (hε : 0 < ε) :
    1 / sqrt ε ≤ 4 * target N t ε := by
  have hp := threshold_pos ε t
  have hv : tolerance ε t ≤ 4 * (ε * N) := by
    apply max_le
    · have h := (div_lt_iff₀ (by positivity : 0 < 3 * (N:ℝ))).mp he
      linarith
    · have h : (t:ℝ) ≤ N := by exact_mod_cast ht
      have hb := mul_le_mul_of_nonneg_left h hε.le
      linarith [show (0:ℝ) ≤ ε*N by positivity]
  have hdiv : 1 / ε ≤ 4 * ((N:ℝ)/tolerance ε t) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hε hp]
    linarith only [hv]
  have hk := Real.sqrt_le_sqrt hdiv
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show sqrt 4 = (2:ℝ) by norm_num] at hk
  have hr := (compare_size N t hε).2
  unfold demand at hr
  have hz : 0 ≤ sqrt ((t:ℝ)*(N-t:ℝ)) / tolerance ε t :=
    div_nonneg (Real.sqrt_nonneg _) hp.le
  linarith only [hr,hk,hz]

theorem complement_cost (hε : 0 < ε) (hu : ε ≤ 1) :
    (complementGrid ε:ℝ) ≤ 673 * (1 / sqrt ε) := by
  have hp := Real.sqrt_pos.mpr hε
  have h := Real.sqrt_le_one.mpr hu
  apply le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*pi*21/sqrt ε)).le
  field_simp
  linarith only [Real.pi_lt_four,h]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
