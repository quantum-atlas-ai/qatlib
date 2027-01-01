/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Bounds
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.Theorem17Quan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A rough Exact_Count proposal valid on both sides of half marking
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

/-- Two preliminary measurements exactly as in Exact_Count. -/
abbrev Rough (N : ℕ) := Fin (exactCountM₀ N) × Fin (exactCountM₀ N)

/-- A single integer proposal, before boosting its probability. -/
def rough (N : ℕ) (z : Rough N) : ℕ :=
  exactCountGrid N (estimate N z.1) (estimate N z.2)

theorem rough_grid (hN : 0 < N) :
    2 ≤ exactCountM₀ N ∧ (exactCountM₀ N:ℝ) ≤ 57 * sqrt N := by
  have h : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hl : 1 < ⌈14 * pi * sqrt N⌉₊ := by
    rw [Nat.lt_ceil]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ pi),
      Real.pi_gt_three]
  refine ⟨hl, ?_⟩
  apply le_trans (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 14 * pi * sqrt N)).le
  linarith only [h,mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Real.sqrt_nonneg N)]

theorem rough_unit (hN : 0 < N) : unit N (exactCountM₀ N) 7 ≤ 1/2 := by
  have hp : 0 < (exactCountM₀ N:ℝ) := by
    exact_mod_cast (show 0 < exactCountM₀ N by have h := (rough_grid hN).1; omega)
  unfold unit
  rw [div_le_iff₀ hp]
  push_cast
  unfold exactCountM₀
  linarith only [Nat.le_ceil (14 * pi * sqrt (N:ℝ))]

theorem height_one {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ N) :
    1 ≤ exactCountRough N x := by
  apply Real.one_le_sqrt.mpr
  have h := mul_le_mul (show 1 ≤ x+1 by linarith) (show 1 ≤ (N:ℝ)-x+1 by linarith)
    (by norm_num) (by positivity)
  simpa only [one_mul] using h

theorem rough_valid (N : ℕ) (z : Rough N) : 2 ≤ rough N z := by
  have h (w : Fin (exactCountM₀ N)) : 1 ≤ exactCountRough N (estimate N w) :=
    height_one (count_range _ _).1 (count_range _ _).2
  have hl : 1 < rough N z := by
    rw [rough, exactCountGrid, Nat.lt_ceil]
    push_cast
    linarith only [le_min (h z.1) (h z.2)]
  exact hl

theorem height_near (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ N)
    (z : Fin (exactCountM₀ N)) (h : close N _ 7 t z) :
    exactCountRough N t ≤ 4 * exactCountRough N (estimate N z) := by
  have ha := (side_bounds ht hu h).1
  have hb := (side_bounds ht hu h).2
  have hp := unit_nonnegative N (exactCountM₀ N) 7
  have h₁ := side_quarter (b:=estimate N z) ht hp (rough_unit hN)
    (by linarith only [(abs_le.mp ha).1])
  have h₂ := side_quarter (b:=(N:ℝ)-estimate N z) (sub_nonneg.mpr hu) hp (rough_unit hN)
    (by linarith only [(abs_le.mp hb).2])
  unfold exactCountRough
  have h₃ : (4:ℝ) = sqrt 16 := by norm_num
  rw [h₃, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
  apply Real.sqrt_le_sqrt
  refine (mul_le_mul h₁ h₂ (by linarith only [hu]) (by linarith only [h₁,ht])).trans ?_
  exact le_of_eq (by ring)

theorem rough_adequate (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ N)
    (z : Rough N) (h₁ : close N _ 7 t z.1) (h₂ : close N _ 7 t z.2) :
    exactCountRough N t ≤ (rough N z:ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  have he : exactCountRough N t / 4 ≤ min (exactCountRough N (estimate N z.1))
      (exactCountRough N (estimate N z.2)) := by
    apply le_min <;> linarith only [height_near hN ht hu _ h₁,height_near hN ht hu _ h₂]
  linarith only [he,height_one ht hu]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
