/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Bounds
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Layers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A square-root window for the two complement calls in Appendix A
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

variable {N M k : ℕ}

/-- Scale for the number v of unmarked inputs. -/
def ratio (ε : ℝ) (N : ℕ) (v : ℝ) := sqrt (v / (ε*N))

/-- The integer complement estimate on two independent labels. -/
def second (ε : ℝ) (N : ℕ) (z : Fin M × Fin M) : ℝ :=
  nextApproxCountL2 ε N (estimate N z.1) (estimate N z.2)

theorem complement_unit {ε : ℝ} (hε : 0 < ε) (N k : ℕ) :
    unit N (complementGrid ε) k ≤ ((k:ℝ) / 168) * sqrt (ε*N) := by
  have h : 168 * pi / sqrt ε ≤ (complementGrid ε:ℝ) := by
    unfold complementGrid
    rw [show 168 * pi = 8 * pi * 21 by ring]
    exact Nat.le_ceil _
  have hp : 0 < (complementGrid ε:ℝ) := lt_of_lt_of_le (by positivity) h
  unfold unit
  apply (div_le_iff₀ hp).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Real.sqrt_mul hε.le]
  exact le_of_eq (by field_simp)

theorem scaled_upper (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) {v : ℝ}
    (hv : 0 ≤ v) (hu : v ≤ N) {z : Fin (complementGrid ε)}
    (h : close N _ k v z) :
    ratio ε N (estimate N z) ≤ ratio ε N v + k := by
  have hp : 0 < sqrt (ε*N) := by positivity
  have h₁ := root_bound hv hu h
  have h₂ := complement_unit hε N k
  have h₃ : ((k:ℝ)/168) * sqrt (ε*N) ≤ k * sqrt (ε*N) :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) k]) hp.le
  rw [ratio, ratio, Real.sqrt_div (count_range N z).1, Real.sqrt_div hv]
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [h₁,h₂,h₃]

theorem close_quarter {ε : ℝ} (hε : 0 < ε) {v : ℝ}
    (hv : ε*N ≤ v) (hu : v ≤ N) {z : Fin (complementGrid ε)}
    (h : close N _ 21 v z) : v/4 ≤ estimate N z := by
  have h₀ : 0 ≤ v := le_trans (by positivity) hv
  have h₁ := (abs_le.mp (side_bounds h₀ hu h).1).1
  have h₂ := complement_unit hε N 21
  have h₃ := Real.sqrt_le_sqrt hv
  have h₄ := unit_nonnegative N (complementGrid ε) 21
  have h₅ : unit N (complementGrid ε) 21 ≤ sqrt v/8 := by
    push_cast at h₂
    linarith only [h₂,h₃]
  have h₆ := mul_le_mul_of_nonneg_left h₅ (Real.sqrt_nonneg v)
  have h₇ := mul_le_mul h₅ h₅ h₄ (h₄.trans h₅)
  nlinarith only [h₁,h₆,h₇,Real.sq_sqrt h₀,h₀]

theorem second_lower {ε : ℝ} (hε : 0 < ε) (hN : 0 < N) {v : ℝ}
    (hv : 0 ≤ v) (hu : v ≤ N) (z : Fin (complementGrid ε) × Fin (complementGrid ε))
    (hx : close N _ 21 v z.1) (hy : close N _ 21 v z.2) :
    ratio ε N v ≤ second ε N z := by
  rcases le_total v (ε*N) with h|h
  · apply le_trans _ (show 1 ≤ second ε N z by
      unfold second
      exact_mod_cast nextApproxCountL2_ge_one ε N (estimate N z.1) (estimate N z.2))
    exact Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr h)
  · have he := nextApproxCountL2_lower_relative hε hN hv
      (close_quarter hε h hu hx) (close_quarter hε h hu hy)
    unfold ratio second
    linarith only [he]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
