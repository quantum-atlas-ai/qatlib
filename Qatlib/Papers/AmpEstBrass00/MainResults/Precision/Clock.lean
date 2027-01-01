/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Precision.Pilot
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The selected clock in the small-tolerance regime
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Precision

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17

variable {M : ℕ}


/-- A precision above the cutoff for Approx_Count. -/
def eps : ℝ := 1 / 1024

theorem admissible : 1 / (3 * (1024:ℝ)) < eps ∧ eps ≤ 1 := by norm_num [eps]

/-- All four fallback samples are on the two central labels. -/
def typical (r : Record 1024 eps) : Prop :=
  (hit r.2.2.1.1 ∧ hit r.2.2.1.2) ∧ (hit r.2.2.2.1 ∧ hit r.2.2.2.2)

theorem first_large (r : Record 1024 eps) : 1358 < proposal r := by
  have he : 1 / sqrt eps = 32 := by
    rw [eps,Real.sqrt_div (by norm_num),Real.sqrt_one,root_size]
    norm_num
  have ha : 27 ≤ (nextApproxCountL1 r.1:ℝ) := by
    unfold nextApproxCountL1
    refine le_trans ?_ (Nat.le_ceil _)
    have hb : (1:ℝ) ≤ 2 ^ basicApproxCountStop 1024 r.1 := one_le_pow₀ (by norm_num)
    nlinarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  rw [first_formula,he]
  have hh := factor_pos eps 1024 r.2.1
  nlinarith only [ha,hh]

/-- The decision to measure all four samples does not depend on the
earlier random outcomes, and the minimum in step 5 equals the fallback. -/
theorem choose_clock (r : Record 1024 eps) (h : typical r) :
    sqrt (1024:ℝ) < proposal r ∧ selected r = 1358 := by
  have hm := first_large r
  have hh : sqrt (1024:ℝ) < proposal r := by rw [root_size]; linarith
  have he : rescue 1024 r.2.2 = 1358 := by
    rw [rescue,proposal_hit _ h.1,proposal_hit _ h.2,max_self]
  refine ⟨hh,?_⟩
  rw [selected,selectScale,Nat.cast_ofNat,ite_eq_left hh,he,Nat.cast_ofNat,min_eq_right hm.le]

theorem clock_size (r : Record 1024 eps) (h : typical r) :
    resolution false r = 42663 ∧ resolution true r = 42664 := by
  have hf : ⌈10 * pi * 1358⌉₊ = 42663 := by
    rw [Nat.ceil_eq_iff (by decide)]
    norm_num
    constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
  have ht : ⌈5 * pi * 1358⌉₊ = 21332 := by
    rw [Nat.ceil_eq_iff (by decide)]
    norm_num
    constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
  simp only [resolution,(choose_clock r h).2,grid,ite_true,Bool.false_eq_true,ite_false,hf,ht]
  norm_num

theorem misses (r : Record 1024 eps) (h : typical r) (b : Bool)
    (z : Fin (resolution b r)) : eps/3 < |estimate 1024 z - 1| := by
  have he : 42663 ≤ resolution b r ∧ resolution b r ≤ 42664 := by
    cases b
    · rw [(clock_size _ h).1]; decide
    · rw [(clock_size _ h).2]; decide
  rw [show eps/3 = 1/3072 by norm_num [eps]]
  exact grid_gap he.1 he.2 z

end Qatlib.Papers.AmpEstBrass00.MainResults.Precision
