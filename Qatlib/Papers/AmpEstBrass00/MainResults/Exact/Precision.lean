/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Exact.Height
public import Qatlib.Papers.AmpEstBrass00.MainResults.Readout.Theorem13
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Rounding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strict one-third error window in Exact_Count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Exact

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open BHMTTh17 AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N M k : ℕ}


/-- The production of an exact integer is independent of tie breaking.
For a successful final count, even a decoder with tolerance 2/3 suffices. -/
theorem tight (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ N)
    (z : Rough N) (h₁ : close N _ 7 t z.1) (h₂ : close N _ 7 t z.2) :
    nextCor4Window (rough N z) 1 N t < 1/3 := by
  let g := rough N z
  have hg : 0 < (g:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (rough_valid N z)
  have ha : 2*pi * sqrt (t*(N-t:ℝ))/g ≤ pi/10 := by
    rw [div_le_div_iff₀ hg (by norm_num : (0:ℝ) < 10)]
    have hb := mul_le_mul_of_nonneg_left (grid_signal hN ht hu z h₁ h₂) Real.pi_pos.le
    linarith only [hb]
  have hb : pi^2 * N / (g:ℝ)^2 ≤ pi^2/900 := by
    rw [div_le_div_iff₀ (by positivity : 0 < (g:ℝ)^2) (by norm_num : (0:ℝ) < 900)]
    have hh : 900*(N:ℝ) ≤ (g:ℝ)^2 := by
      have h := pow_le_pow_left₀ (by positivity) (grid_input N z) 2
      rw [mul_pow,Real.sq_sqrt (by positivity)] at h
      norm_num at h
      exact h
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg pi)]
  unfold nextCor4Window
  rw [Nat.cast_one,one_pow,mul_one,mul_one]
  change 2*pi * sqrt (t*(N-t:ℝ))/g + pi^2 * N / (g:ℝ)^2 < 1/3
  nlinarith only [ha,hb,Real.pi_lt_d2,Real.pi_pos]

theorem integer {t : ℕ} {d : (m : ℕ) → Fin m → ℤ}
    (hd : permissible N d) (x : Fin M) (h : |estimate N x - t| < 1/3) : d M x = t := by
  have hh : |(d M x:ℝ)-t| < 1 := by
    apply lt_of_le_of_lt (abs_sub_le _ (estimate N x) _)
    linarith only [hd M x,h]
  have hl : (-1:ℤ) < d M x - t := by
    exact_mod_cast (abs_lt.mp hh).1
  have hu : d M x - t < (1:ℤ) := by
    exact_mod_cast (abs_lt.mp hh).2
  omega

def enoughReadings (S : Finset (Fin N)) (z : Rough N) :=
  close N _ 7 S.card z.1 ∧ close N _ 7 S.card z.2

theorem frequent (hN : 0 < N) (S : Finset (Fin N)) :
    5/6 ≤ chance (roughLaw hN S) (enoughReadings S) := by
  have h := window hN S (rough_grid hN).1 (k:=7) (by decide)
  norm_num at h
  exact (le_trans (by norm_num : (5:ℝ)/6 ≤ (11/12)*(11/12))
    (both_lower _ _ (by norm_num) (by norm_num) h h))

def conditional (hN : 0 < N) (S : Finset (Fin N)) (d : (m : ℕ) → Fin m → ℤ)
    (z : Rough N) :=
  chance (counting hN S (rough_valid N z)) (fun x => d _ x = S.card)

theorem final_good (hN : 0 < N) (S : Finset (Fin N))
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d)
    (z : Rough N) (h : enoughReadings S z) :
    8/pi^2 ≤ conditional hN S d z := by
  have hg := rough_valid N z
  have hw : 8/pi^2 ≤ chance (counting hN S hg) (close N _ 1 S.card) :=
    (Readout.theorem13 hN S (lt_of_lt_of_le (by decide : 0 < 2) hg)).1
  refine hw.trans (subevent _ fun x hx => integer hd x ?_)
  exact lt_of_le_of_lt hx (tight hN (by positivity) (within S) z h.1 h.2)

theorem exact_success (hN : 0 < N) (S : Finset (Fin N))
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d) :
    2/3 < (roughLaw hN S).expect (conditional hN S d) := by
  have hm := mul_le_mul_of_nonneg_left (frequent hN S) (by positivity : 0 ≤ 8/pi^2)
  apply lt_of_lt_of_le _ (hm.trans (restrict_lower _ _ (f:=conditional hN S d)
    (fun _ => positive_chance _ _) (final_good hN S hd)))
  field_simp
  nlinarith only [Real.pi_pos, Real.pi_lt_d2]

end Qatlib.Papers.AmpEstBrass00.MainResults.Exact
