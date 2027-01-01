/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coherent bath accumulation at a fixed total time

In the example for Eqs. (15)–(16) the system coherence is multiplied by
`1 - a + i a √τ` at each interaction. An invariant on the real and imaginary
parts keeps the imaginary drift from cancelling in the full product.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath


/-- Magnitude of the joint Pauli rotation for the time step `τ`. -/
def angle (τ : ℝ) : ℝ := Real.sqrt (τ + τ ^ 2)

/-- Coefficient multiplying the scaled Hamiltonian in its exponential. -/
def sinc (τ : ℝ) : ℝ := Real.sin (angle τ) / angle τ

/-- One-step coherence multiplier of the centred, nonstationary bath. -/
def factor (τ : ℝ) : ℂ :=
  let a : ℝ := 2 * τ * sinc τ ^ 2
  1 - (a : ℂ) + ((a * Real.sqrt τ : ℝ) : ℂ) * Complex.I

theorem angle_pos {τ : ℝ} (hτ : 0 < τ) : 0 < angle τ := by
  unfold angle
  positivity

theorem angle_sq {τ : ℝ} (hτ : 0 ≤ τ) : angle τ ^ 2 = τ + τ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem sinc_bounds {τ : ℝ} (hτ : 0 < τ) (hs : τ ≤ 1 / 16) :
    1 / 2 ≤ sinc τ ∧ sinc τ ≤ 1 := by
  have hp := angle_pos hτ
  have hr : angle τ ^ 2 ≤ 1 := by
    rw [angle_sq hτ.le]
    nlinarith
  refine ⟨(le_div_iff₀ hp).2 ?_, (div_le_iff₀ hp).2 ?_⟩
  · linarith [Real.sin_ge_sub_cube hp.le, mul_le_mul_of_nonneg_left hr hp.le]
  · simpa using Real.sin_le hp.le

/-- Lower and upper estimates for the real and imaginary parts of a power
of a short complex multiplier. -/
theorem accumulate {τ u a : ℝ} (hτ : 0 ≤ τ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ha : τ / 2 ≤ a) (ha' : a ≤ 2 * τ)
    (z : ℂ) (hre : z.re = 1 - a) (him : z.im = a * u)
    (j : ℕ) (hj : j * τ ≤ 1 / 16) :
    1 - 4 * (j * τ) ≤ (z ^ j).re ∧ (z ^ j).re ≤ 1 ∧
    j * τ * u / 4 ≤ (z ^ j).im ∧ (z ^ j).im ≤ 2 * (j * τ) * u := by
  have ha0 : 0 ≤ a := by linarith
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast at hj
    have hj' : j * τ ≤ 1 / 16 := by linarith
    obtain ⟨h1,h2,h3,h4⟩ := ih hj'
    have h5 : 3 / 4 ≤ (z ^ j).re := by linarith
    have h6 : (z ^ j).im ≤ u / 8 := by
      linarith [mul_le_mul_of_nonneg_right hj' hu]
    have hr : 0 ≤ (z ^ j).re := by linarith
    have hi : 0 ≤ (z ^ j).im := by
      exact le_trans (by positivity) h3
    have hm : (z ^ j).im ≤ 1 := by linarith
    have hd : 0 ≤ (z ^ j).re + u * (z ^ j).im := by positivity
    have hd' : (z ^ j).re + u * (z ^ j).im ≤ 2 := by
      linarith [mul_le_mul_of_nonneg_right hu' hi]
    have ht : u / 2 ≤ u * (z ^ j).re - (z ^ j).im := by
      linarith [mul_le_mul_of_nonneg_left h5 hu]
    have ht' : u * (z ^ j).re - (z ^ j).im ≤ u := by
      linarith [mul_le_mul_of_nonneg_left h2 hu]
    rw [pow_succ, Complex.mul_re, Complex.mul_im, hre, him]
    push_cast
    refine ⟨?_,?_,?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_left hd' ha0]
    · linarith [mul_nonneg ha0 hd]
    · linarith [mul_le_mul ha ht (by positivity) ha0]
    · linarith [mul_le_mul_of_nonneg_left ht' ha0, mul_le_mul_of_nonneg_right ha' hu]

/-- The second-order truncation keeps the same mixed term with no sinc factor. -/
def secondFactor (τ : ℝ) : ℂ :=
  1 - ((2 * τ : ℝ) : ℂ) + ((2 * τ * Real.sqrt τ : ℝ) : ℂ) * Complex.I

theorem secondFactor_im_lower {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (hn : 0 < n)
    (ht : n * τ ≤ 1 / 16) :
    n * τ * Real.sqrt τ / 4 ≤ (secondFactor τ ^ n).im := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht' : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have ha : τ / 2 ≤ 2 * τ := by linarith
  exact (accumulate hτ.le (Real.sqrt_nonneg _) ht' ha le_rfl (secondFactor τ)
    (by simp [secondFactor]) (by simp [secondFactor]) n ht).2.2.1

/-- A drift of order `τ^(3/2)` adds coherently up to a fixed total time. -/
theorem factor_im_lower {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (hn : 0 < n)
    (ht : n * τ ≤ 1 / 16) :
    n * τ * Real.sqrt τ / 4 ≤ (factor τ ^ n).im := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : τ ≤ 1 / 16 := by nlinarith
  obtain ⟨hl,hh⟩ := sinc_bounds hτ hs
  have ht' : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have ha : τ / 2 ≤ 2 * τ * sinc τ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 / 4 ≤ sinc τ ^ 2 by nlinarith) hτ.le]
  have ha' : 2 * τ * sinc τ ^ 2 ≤ 2 * τ := by
    exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  exact (accumulate hτ.le (Real.sqrt_nonneg _) ht' ha ha' (factor τ)
    (by simp [factor, -Complex.ofReal_pow]) (by simp [factor, -Complex.ofReal_pow]) n ht).2.2.1

end Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
