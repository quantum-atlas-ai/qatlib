/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Rescue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The strict fallback inequality in Step 4 of Approx_Count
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


variable {N : ℕ}

theorem rough_strict (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ N)
    (z : Rough N) (h₁ : close N _ 7 t z.1) (h₂ : close N _ 7 t z.2) :
    exactCountRough N t < (rough N z:ℝ) := by
  apply lt_of_lt_of_le _ (Nat.le_ceil _)
  have h : exactCountRough N t / 4 ≤ min (exactCountRough N (estimate N z.1))
      (exactCountRough N (estimate N z.2)) := by
    apply le_min <;> linarith only [height_near hN ht hu _ h₁,height_near hN ht hu _ h₂]
  linarith only [h,height_one ht hu]

theorem pair_strict (hN : 0 < N) (S : Finset (Fin N)) :
    5/6 ≤ chance (roughLaw hN S)
      (fun z => exactCountRough N S.card < (rough N z:ℝ)) := by
  have h := window hN S (rough_grid hN).1 (k:=7) (by decide)
  norm_num at h
  have ha := both_lower _ _ (by norm_num) (by norm_num) h h
  refine (le_trans (by norm_num : (5:ℝ)/6 ≤ (11/12)*(11/12)) ha).trans (subevent _ ?_)
  intro z hz
  exact rough_strict hN (by positivity) (within S) z hz.1 hz.2

/-- Taking the larger of two independent proposals realizes the stated
strict lower event with probability at least 35/36. -/
theorem fallback_strict (hN : 0 < N) (S : Finset (Fin N)) :
    35/36 ≤ chance (rescueLaw hN S)
      (fun z => exactCountRough N S.card < (rescue N z:ℝ)) := by
  let E := fun z : Rough N => exactCountRough N S.card < (rough N z:ℝ)
  have hp : 5/6 ≤ chance (roughLaw hN S) E := pair_strict hN S
  have hu : chance (roughLaw hN S) E ≤ 1 := by
    rw [← sub_nonneg,← exclude]
    exact positive_chance _ _
  have he := one_of_two (roughLaw hN S) E
  have h : (35:ℝ)/36 ≤ 1 - (1 - chance (roughLaw hN S) E)^2 := by
    nlinarith only [hp,hu]
  apply le_trans (h.trans_eq he.symm)
  apply subevent
  intro z hz
  rw [rescue,Nat.cast_max,lt_max_iff]
  exact hz

theorem fallback_mean (hN : 0 < N) (S : Finset (Fin N)) :
    35/36 * exactCountRough N S.card ≤
      (rescueLaw hN S).expect (fun z => (rescue N z:ℝ)) ∧
    (rescueLaw hN S).expect (fun z => (rescue N z:ℝ)) ≤
      2000 * exactCountRough N S.card := by
  refine ⟨?_,rescue_mean hN S⟩
  have hh := mul_le_mul_of_nonneg_left (fallback_strict hN S)
    (show 0 ≤ exactCountRough N S.card from Real.sqrt_nonneg _)
  rw [mul_comm]
  exact hh.trans (restrict_lower _ _ (fun z => by positivity) (fun _ hz => hz.le))

end Qatlib.Papers.AmpEstBrass00.MainResults.Precision
