/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Fractional.Target
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The recorded median loop almost always exits at precision 32 on this input
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Fractional

open Real (pi sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.CountRel
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix (chance positive_chance exclude)
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N P : ℕ} {φ a b : ℝ}

variable (U : Preparation 4096) (F : Fin 4096 → Bool)
variable (ht : (sourceMarked F).card = 93)
include ht

/-- At all three earlier clocks the frequency remains below the pilot
continuation threshold. -/
theorem before (i : ℕ) (hi : i < 3) : fire U F i ≤ risk 4096 := by
  have hp : 0 < (sourceMarked F).card := by omega
  have hh : 2*(sourceMarked F).card ≤ 4096 := by omega
  rw [fire_eq]
  apply early_rate _ _ _ _ (grid_valid i) hh
  have hq := (phase_scale hp hh).2
  have hr : 6 ≤ Real.sqrt ((4096:ℕ) / ((sourceMarked F).card:ℝ)) := by
    rw [ht]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hg : grid i ≤ 16 := (grid_mono.monotone (show i ≤ 2 by omega)).trans (by decide)
  have hv := (phase_pos hp hh).le
  change (grid i : ℝ) * _ ≤ _
  linarith only [hq, mul_le_mul_of_nonneg_left hr hv,
    mul_le_mul_of_nonneg_right (show (grid i:ℝ) ≤ 16 by exact_mod_cast hg) hv]

/-- At grid 32 the probability of continuing is exponentially small in
the batch size. The proof uses the measured folded-label distribution. -/
theorem at_target : 1 - fire U F 3 ≤ risk 4096 := by
  have ho : 2 * (sourceMarked F).card ≤ 4096 := by omega
  let V : Preparation 32 := walsh 5
  let r := pairs 4096
  have hb : chance (sample V U F) (fun z => ¬ 1 < sourceFold 32 z) ≤ 99/200 := by
    simp only [not_lt]
    rw [symmetric_event V U F (by decide) ho _ (fun z => by rw [fold_mirror])]
    apply pilot_mass
    rw [phase_probability U.pos ho, ht]
    norm_num
  have hm := majority (sample V U F) r (fun z => ¬ 1 < sourceFold 32 z)
    (fun ω => ¬ fires r ω) (99/200) (by norm_num) hb
    (fun ω h => by convert! continue_majority (by decide : 2 ≤ 32) r ω h using 4)
  rw [stay_rate] at hm
  norm_num at hm
  change 1 - rate V U F r ≤ (9999/10000 : ℝ)^r
  linarith only [hm]

/-- A union bound over the first four amplified decisions leaves at
most probability 1/250 on every other first-stop history combined. -/
theorem at_three : 249/250 ≤ stop U F 3 := by
  have hh (i : ℕ) (hi : i ∈ range 3) :
      stop U F i ≤ risk 4096 :=
    (stop_bounds U F i).2.2.trans (before U F ht i (mem_range.mp hi))
  have ha := sum_le_sum hh
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at ha
  have hb := total_risk (show 2 ≤ 4096 by decide)
  have h₀ := risk_nonneg 4096
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 4096)) h₀
  have hx : 1 - fire U F 3 ≤ risk 4096 := at_target U F ht
  have hy := mul_le_mul_of_nonneg_right (reach_bounds U F 3).2
    (sub_nonneg.mpr (fire_bounds U F 3).2)
  rw [stop]
  linarith only [ha,hb,hm,hx,hy,partial_mass U F 3]

end Qatlib.Papers.QCounting98.MainResults.Fractional
