/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.LateCompare
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.TerminalSpeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating short runs from the exponentially slow regime

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Motion

open Real
open scoped Topology

/-- Upper bound for amplitudes in every run of length at most n cubed. -/
def short (n : ℕ) := (1+2*(n:ℝ)^4)*(1/sqrt 2)^n

/-- All additive terms in the large-time estimate that are independent of T. -/
def leftover (n : ℕ) :=
  4 * (16000000/(n:ℝ) + 64*((n:ℝ)*(1/sqrt 2)^n)) + (1/2:ℝ)^n

/-- The two errors vanish, with no dependence on the input duration. -/
theorem decays : Tendsto short atTop (𝓝 0) ∧ Tendsto leftover atTop (𝓝 0) := by
  have hp : 0 ≤ 1 / sqrt 2 := by positivity
  have hu : 1 / sqrt 2 < 1 := (div_lt_one (by positivity)).mpr (by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2])
  have hx := tendsto_pow_atTop_nhds_zero_of_lt_one hp hu
  have hy := tendsto_pow_const_mul_const_pow_of_lt_one 4 hp hu
  have hz := tendsto_pow_const_mul_const_pow_of_lt_one 1 hp hu
  constructor
  · unfold short
    simpa only [add_mul,one_mul,mul_assoc,mul_zero,add_zero] using
      hx.add (hy.const_mul 2)
  · have ha : Tendsto (fun n : ℕ => 16000000/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hb := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    unfold leftover
    simpa only [pow_one,mul_zero,add_zero] using
      ((ha.add (hz.const_mul 64)).const_mul 4).add hb

/-- A polynomial-time run never reaches the marked state with large probability
once the register is sufficiently large. -/
theorem short_bound (hn : 1 ≤ n) (ht : 0 < T) (hs : T ≤ (n:ℝ)^3) :
    sqrt (success (perturbedPot (n := n)) T) ≤ short n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (corner_time n ht).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right ?_ _) (by positivity))
  calc
    _ ≤ (n:ℝ)^3 * (2*n) := mul_le_mul hs (by linarith) (by positivity) (by positivity)
    _ = 2*(n:ℝ)^4 := by ring

/-- For longer runs, the residual term of the midpoint estimate can be
bounded independently of T, leaving only a linear coupling term. -/
theorem long_bound (hn : 1 ≤ n) (ht : (n:ℝ)^3 ≤ T) :
    4 * Tracking.tolerance n T + (1+T*((n:ℝ)+1))*(1/2:ℝ)^n ≤
      leftover n + T*((n:ℝ)+1)*(1/2:ℝ)^n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have h1 : (n:ℝ)+1 ≤ 2*n := by linarith
  have h2 : 4000000 * ((n:ℝ)+1)^2 / T ≤ 16000000/(n:ℝ) := by
    calc
      _ ≤ 4000000 * (2*(n:ℝ))^2 / (n:ℝ)^3 :=
        by gcongr
      _ = _ := by field_simp; ring
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1/sqrt 2)^n by positivity)
  unfold Tracking.tolerance Tracking.remainder leftover
  linarith

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
