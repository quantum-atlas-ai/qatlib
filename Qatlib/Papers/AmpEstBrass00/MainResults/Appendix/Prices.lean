/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Records
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two scales in Theorem 18 on the complete range of densities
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

variable {ε : ℝ} {t : ℕ}

/-- Resolution demanded by a window of width d. -/
def demand (N t : ℕ) (d : ℝ) : ℝ :=
  sqrt ((N:ℝ)/d) + sqrt ((t:ℝ)*(N-t:ℝ))/d

/-- The two thresholds for exact and relative rounding meet at εt = 1. -/
def tolerance (ε : ℝ) (t : ℕ) := max 1 (ε*t)

/-- The published floor-based scale S. -/
def target (N t : ℕ) (ε : ℝ) := demand N t (nextApproxCountPrecision t ε)

theorem source_size (N t : ℕ) (ε : ℝ) :
    target N t ε = nextApproxCountScale N t ε := rfl

theorem tolerance_bounds (t : ℕ) (hε : 0 < ε) :
    tolerance ε t ≤ nextApproxCountPrecision t ε ∧
    nextApproxCountPrecision t ε ≤ 2 * tolerance ε t := by
  by_cases he : ε*t < 1
  · rw [nextApproxCountPrecision_eq_one (by positivity) he, tolerance, max_eq_left he.le]
    norm_num
  · rw [tolerance, max_eq_right (le_of_not_gt he)]
    refine ⟨?_,(nextApproxCountPrecision_bounds (le_of_not_gt he)).2⟩
    exact (Int.lt_floor_add_one (ε*t)).le

theorem demand_mono (N t : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    demand N t b ≤ demand N t a := by
  unfold demand
  exact add_le_add (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) ha hab))
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) ha hab)

theorem compare_size (N t : ℕ) (hε : 0 < ε) :
    target N t ε ≤ demand N t (tolerance ε t) ∧
    demand N t (tolerance ε t) ≤ 2 * target N t ε := by
  let d := tolerance ε t
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨hl,hu⟩ := tolerance_bounds t hε
  refine ⟨demand_mono N t hd hl, ?_⟩
  have hf := demand_mono N t (hd.trans_le hl) hu
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2))
  unfold demand
  rw [mul_add]
  apply add_le_add
  · have hh : 0 < tolerance ε t := hd
    have hg : (N:ℝ) / tolerance ε t ≤ 4 * (N / (2 * tolerance ε t)) := by
      field_simp
      linarith only [Nat.cast_nonneg (α:=ℝ) N]
    have hy := Real.sqrt_le_sqrt hg
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show sqrt 4 = (2:ℝ) by norm_num] at hy
    exact hy
  · exact le_of_eq (by field_simp)

theorem proposal_scale (hN : 0 < N) (ht : 0 < t) (hu : t ≤ N) (hε : 0 < ε) :
    1 / sqrt ε * pilotScale N t * (1 + ratio ε N ((N:ℝ)-t)) =
      demand N t (ε*t) := by
  have hb : 0 ≤ (N:ℝ)-t := sub_nonneg.mpr (by exact_mod_cast hu)
  have he := Real.sq_sqrt hε.le
  have hh := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) t)
  rw [pilotScale, ite_eq_right ht.ne', ratio, demand,
    Real.sqrt_div (by positivity : (0:ℝ) ≤ N), Real.sqrt_div hb, Real.sqrt_div (by positivity),
    Real.sqrt_mul hε.le, Real.sqrt_mul hε.le, Real.sqrt_mul (Nat.cast_nonneg t)]
  rw [mul_add, mul_one]
  congr 1
  · field_simp
  · field_simp
    rw [he, hh]
    ring

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
