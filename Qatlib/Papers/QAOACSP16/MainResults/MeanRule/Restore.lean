/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlling the change from the smooth test to the printed rule

The change is charged to the probability of the central interval,
using the actual second moment of the uncentered derivative sum.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
variable (p : Fin m → FinDist P) (u z : Fin m → P → ℝ) (S : Finset (Fin m))
variable {H T η : ℝ}

/-- The band average is nonnegative for every real cutoff. -/
theorem band_mass (T : ℝ) : 0 ≤ test p z S (band T) :=
  (Avg.constant (independentSampleLaw p) 0).ge.trans (Avg.mono _ fun _ => band_nonneg _ _)

/-- The mean of the derivative test is nonnegative. -/
theorem slope_mean (T : ℝ) : 0 ≤ test p z S (slope T) :=
  (Avg.constant (independentSampleLaw p) 0).ge.trans (Avg.mono _ fun _ => slope_nonneg _ _)

/-- Correlation with the tested variable itself approximates its
absolute first moment. -/
theorem self_test (hT : 0 ≤ T) :
    T^2 * (test p z S abs - T) ≤ score p z z S (ramp T) := by
  have h := Avg.mono (independentSampleLaw p) fun ω => self hT (subtotal z S ω)
  rw [Avg.mul,Avg.sub,Avg.constant] at h
  exact h

variable (hu : ∀ i, (p i).expect (u i) = 0) (ha : ∀ i t, |u i t| ≤ 1)
variable (hH : 0 < H) (hs : (S.card:ℝ) ≤ H^2) (hη : 0 < η)
include hu ha hH hs hη

/-- Cost of changing a bounded test inside a rare band. -/
theorem band_cost (hm : test p z S (band T) ≤ η^2) :
    (independentSampleLaw p).expect
      (fun ω => |subtotal u S ω| * band T (subtotal z S ω)) ≤ η*H := by
  have h (ω : Fin m → P) :
      2*η*H * (|subtotal u S ω| * band T (subtotal z S ω)) ≤
        η^2 * subtotal u S ω ^ 2 + H^2 * band T (subtotal z S ω) := by
    have hh := sq_nonneg (η*|subtotal u S ω| - H*band T (subtotal z S ω))
    rw [sub_sq,mul_pow,sq_abs,mul_pow,band_sq] at hh
    linarith only [hh]
  have he := Avg.mono (independentSampleLaw p) h
  rw [Avg.mul,Avg.add,Avg.mul,Avg.mul] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*η*H)
  unfold test at hm
  linarith only [he,mul_le_mul_of_nonneg_left ((second_le p u hu ha S).trans hs)
    (sq_nonneg η),mul_le_mul_of_nonneg_left hm (sq_nonneg H)]

/-- The printed score differs from the smoothed score by at most
η times the natural scale H, for either tie bit. -/
theorem sign_cost (hT : 0 ≤ T) (hm : test p z S (band T) ≤ η^2) (b : Bool) :
    score p u z S (ramp T) ≤ T^2 * (score p u z S (sign b) + η*H) := by
  have h := Avg.mono (independentSampleLaw p)
    fun ω => restore hT b (subtotal z S ω) (subtotal u S ω)
  rw [Avg.mul,Avg.add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (band_cost p u z S hu ha hH hs hη hm)) (sq_nonneg _))

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
