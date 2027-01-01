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
# How large the two preliminary counts make the final grid
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Exact

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open BHMTTh17 AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N M k : ℕ}


theorem side_half {x y u : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ u) (hu : u ≤ 1/2)
    (h : x-y ≤ 2 * sqrt x * u + u^2) : x ≤ 2*(y+1) := by
  have hm := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg x)
  have hs := pow_le_pow_left₀ hp hu 2
  nlinarith only [h,hm,hs,sq_nonneg (sqrt x - 1),Real.sq_sqrt hx]

theorem product_control (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ N)
    {z : Fin (exactCountM₀ N)} (h : close N _ 7 t z) :
    t*(N-t:ℝ) ≤ 2*((estimate N z+1)*((N:ℝ)-estimate N z+1)) := by
  obtain ⟨ha,hb⟩ := side_bounds ht hu h
  have hp := unit_nonnegative N (exactCountM₀ N) 7
  have hx := (count_range N z).1
  have hy := (count_range N z).2
  rcases le_total (estimate N z) t with he|he
  · have hs := side_half (y:=estimate N z) ht hp (rough_unit hN)
      (by linarith only [(abs_le.mp ha).1])
    rw [← mul_assoc]
    exact mul_le_mul hs (by linarith only [he]) (sub_nonneg.mpr hu) (by positivity)
  · have hs := side_half (y:=(N:ℝ)-estimate N z) (sub_nonneg.mpr hu) hp (rough_unit hN)
      (by linarith only [(abs_le.mp hb).2])
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul (by linarith only [he]) hs (sub_nonneg.mpr hu) (by positivity)

theorem height_control (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ N)
    {z : Fin (exactCountM₀ N)} (h : close N _ 7 t z) :
    20 * sqrt (t*(N-t:ℝ)) ≤ 30 * exactCountRough N (estimate N z) := by
  have hs : sqrt 2 ≤ (3:ℝ)/2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he := Real.sqrt_le_sqrt (product_control hN ht hu h)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at he
  unfold exactCountRough
  linarith only [he,mul_le_mul_of_nonneg_right hs
    (Real.sqrt_nonneg ((estimate N z+1)*((N:ℝ)-estimate N z+1)))]

theorem height_input {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ N) :
    sqrt N ≤ exactCountRough N x := by
  apply Real.sqrt_le_sqrt
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hu)]

theorem grid_input (N : ℕ) (z : Rough N) : 30 * sqrt N ≤ (rough N z:ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_min (height_input (count_range _ _).1 (count_range _ _).2)
    (height_input (count_range _ _).1 (count_range _ _).2)

theorem grid_signal (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ N)
    (z : Rough N) (h₁ : close N _ 7 t z.1) (h₂ : close N _ 7 t z.2) :
    20 * sqrt (t*(N-t:ℝ)) ≤ (rough N z:ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  rcases le_total (exactCountRough N (estimate N z.1))
    (exactCountRough N (estimate N z.2)) with h|h
  · rw [min_eq_left h]
    exact height_control hN ht hu h₁
  · rw [min_eq_right h]
    exact height_control hN ht hu h₂

end Qatlib.Papers.AmpEstBrass00.MainResults.Exact
