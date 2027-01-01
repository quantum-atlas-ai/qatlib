/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Prices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sufficient final resolution for every marking density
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

/-- Each summand of the demand controls one term in the final window. -/
def need (N t : ℕ) (d : ℝ) :=
  max (sqrt ((N:ℝ)/d)) (sqrt ((t:ℝ)*(N-t:ℝ))/d)

theorem between (N t : ℕ) {d : ℝ} (hd : 0 < d) :
    need N t d ≤ demand N t d ∧ demand N t d ≤ 2 * need N t d := by
  let x := sqrt ((N:ℝ)/d)
  let y := sqrt ((t:ℝ)*(N-t:ℝ))/d
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := div_nonneg (Real.sqrt_nonneg _) hd.le
  exact ⟨max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left hx),
    show x+y ≤ 2 * max x y by linarith only [le_max_left x y,le_max_right x y]⟩

theorem threshold_pos (ε : ℝ) (t : ℕ) : 0 < tolerance ε t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem rescue_dominates (N : ℕ) (ht : t ≤ N) (ε : ℝ) :
    need N t (tolerance ε t) ≤ exactCountRough N t := by
  have h : (t:ℝ) ≤ N := by exact_mod_cast ht
  have he : 1 ≤ tolerance ε t := le_max_left _ _
  unfold need exactCountRough
  apply max_le
  · apply Real.sqrt_le_sqrt
    apply le_trans (div_le_self (by positivity) he)
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sub_nonneg.mpr h)]
  · apply le_trans (div_le_self (Real.sqrt_nonneg _) he)
    apply Real.sqrt_le_sqrt
    linarith only [Nat.cast_nonneg (α:=ℝ) N]

theorem first_dominates (hN : 0 < N) (S : Finset (Fin N)) (hε : 0 < ε) (hu : ε ≤ 1) :
    demand N S.card (tolerance ε S.card) ≤
      1 / sqrt ε * pilotScale N S.card * (1 + ratio ε N Sᶜ.card) := by
  rcases Nat.eq_zero_or_pos S.card with h|h
  · rw [h]
    have a : 1 ≤ 1 / sqrt ε := (one_le_div (Real.sqrt_pos.mpr hε)).mpr (Real.sqrt_le_one.mpr hu)
    have b : 1 ≤ 1 + ratio ε N Sᶜ.card := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    simp only [demand,tolerance,Nat.cast_zero,mul_zero,max_eq_left zero_le_one,div_one,
      zero_mul, Real.sqrt_zero, add_zero, pilotScale, ite_true]
    exact le_trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) a)
      (le_mul_of_one_le_right (by positivity) b)
  · rw [other, proposal_scale hN h (by simpa using S.card_le_univ) hε]
    exact demand_mono _ _ (by positivity) (le_max_right _ _)

theorem proposal_adequate (hN : 0 < N) (S : Finset (Fin N)) (hε : 0 < ε) (hu : ε ≤ 1)
    (r : Record N ε) (h : reliable S r) :
    need N S.card (tolerance ε S.card) ≤ proposal r := by
  rw [first_formula]
  apply (between N S.card (threshold_pos ε S.card)).1.trans
  apply (first_dominates hN S hε hu).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left h.1 (by positivity))
    (add_le_add_right h.2.1 1) (by unfold ratio; positivity) (by positivity)

/-- On reliable records the branch condition and the minimum preserve
the required resolution, even if there are more marks than nonmarks. -/
theorem enough (hN : 0 < N) (S : Finset (Fin N)) (hε : 0 < ε) (hu : ε ≤ 1)
    (r : Record N ε) (h : reliable S r) :
    need N S.card (tolerance ε S.card) ≤ selected r := by
  have hf := proposal_adequate hN S hε hu r h
  have he := (rescue_dominates N (show S.card ≤ N by simpa using S.card_le_univ) ε).trans h.2.2
  unfold selected selectScale
  split
  · exact le_min hf he
  · exact hf

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
