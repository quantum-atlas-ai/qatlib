/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint-symmetric counting bounds on a single observation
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

/-- Additive square-root error unit obtained from a counting window. -/
def unit (N M k : ℕ) := pi * k * sqrt N / M

theorem unit_nonnegative (N M k : ℕ) : 0 ≤ unit N M k := by
  unfold unit
  positivity

theorem majorant (M k : ℕ) {t a : ℝ} (ha : 0 ≤ a)
    (h : t * ((N:ℝ) - t) ≤ a * N) :
    nextCor4Window M k N t ≤ 2 * sqrt a * unit N M k + unit N M k ^ 2 := by
  have he : sqrt (t * ((N:ℝ) - t)) ≤ sqrt a * sqrt N := by
    rw [← Real.sqrt_mul ha]
    exact Real.sqrt_le_sqrt h
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * pi * k))
    (by positivity : (0:ℝ) ≤ M)
  unfold nextCor4Window unit
  apply le_trans (add_le_add_left hh _)
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

theorem side_bounds {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ N) {z : Fin M}
    (h : close N M k t z) :
    |estimate N z - t| ≤ 2 * sqrt t * unit N M k + unit N M k ^ 2 ∧
    |estimate N z - t| ≤
      2 * sqrt ((N:ℝ) - t) * unit N M k + unit N M k ^ 2 := by
  unfold close at h
  constructor
  · exact h.trans (majorant M k ht (mul_le_mul_of_nonneg_left (sub_le_self _ ht) ht))
  · apply h.trans (majorant M k (sub_nonneg.mpr hu) _)
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hu)

theorem root_bound {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ N) {z : Fin M}
    (h : close N M k t z) : sqrt (estimate N z) ≤ sqrt t + unit N M k := by
  have hp := unit_nonnegative N M k
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  have he := (abs_le.mp (side_bounds ht hu h).1).2
  rw [add_sq, Real.sq_sqrt ht]
  linarith only [he]

theorem side_quarter {a b u : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ u) (hu : u ≤ 1/2)
    (he : a - b ≤ 2 * sqrt a * u + u^2) : a + 1 ≤ 4 * (b + 1) := by
  have hsq := Real.sq_sqrt ha
  have h₁ := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg a)
  have h₂ := mul_le_mul hu hu hp (by norm_num)
  nlinarith only [he,h₁,h₂,hsq,sq_nonneg (sqrt a - 1)]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
