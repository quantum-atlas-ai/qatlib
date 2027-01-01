/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.TransitionRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rational derivative certificates at the two switching wells
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- Standard deviation of one biased bit. -/
def spread (p : ℝ) := √(p*(1-p))

/-- Parameter interval certified for the angular switch in Figure 2. -/
def Window (s : ℝ) := s ∈ Set.Ioo (8681/20000:ℝ) (4341/10000)

/-- Positivity of the fluctuation scale in the interior. -/
theorem spread_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) : 0 < spread p :=
  sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))

/-- The square of the scale is the one-bit variance. -/
theorem spread_sq (hp : p ∈ Set.Ioo (0:ℝ) 1) : (spread p)^2 = p*(1-p) :=
  sq_sqrt (mul_pos hp.1 (sub_pos.mpr hp.2)).le

/-- Clearing the positive square root in the cubic slope. -/
theorem clear_derivative (s : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    spread p*V₁ 3 s p = 2*(1-s)*(2*p-1)+4*(1-p)*(3-7*p)*(s*spread p) := by
  have hz := (spread_pos hp).ne'
  unfold spread at hz ⊢
  unfold V₁ Triple.slope grad
  norm_num only [Nat.cast_ofNat]
  field_simp
  ring

/-- A left-hand stationary point lies to the right of 0.059. -/
theorem left_start (hs : Window s) : V₁ 3 s (59/1000) < 0 := by
  have hh : (59/1000:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have hu : spread (59/1000) ≤ 2357/10000 :=
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  apply neg_of_mul_neg_right _ (spread_pos hh).le
  rw [clear_derivative s hh]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ s by linarith only [hs.1]),hs.2]

/-- Opposite slope sign at 0.060. -/
theorem left_end (hs : Window s) : 0 < V₁ 3 s (6/100) := by
  have hh : (6/100:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have hu : 2374/10000 ≤ spread (6/100) := le_sqrt_of_sq_le (by norm_num)
  apply pos_of_mul_pos_right _ (spread_pos hh).le
  rw [clear_derivative s hh]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ s by linarith only [hs.1]),hs.1]

/-- Negative slope at 0.700. -/
theorem right_start (hs : Window s) : V₁ 3 s (7/10) < 0 := by
  have hh : (7/10:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have hu : 4582/10000 ≤ spread (7/10) := le_sqrt_of_sq_le (by norm_num)
  apply neg_of_mul_neg_right _ (spread_pos hh).le
  rw [clear_derivative s hh]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ s by linarith only [hs.1]),hs.1]

/-- Positive slope at 0.701. -/
theorem right_end (hs : Window s) : 0 < V₁ 3 s (701/1000) := by
  have hh : (701/1000:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have hu : spread (701/1000) ≤ 4579/10000 :=
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  apply pos_of_mul_pos_right _ (spread_pos hh).le
  rw [clear_derivative s hh]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ s by linarith only [hs.1]),hs.2]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
