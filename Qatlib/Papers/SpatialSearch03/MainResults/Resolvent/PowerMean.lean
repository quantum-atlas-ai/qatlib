/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerMoment
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecondError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact angular quadrature for the regularized moments

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

variable {j : ℕ}

/-- Mean of the pth power of the regularized reciprocal at scale 2^j. -/
def powerMean (d p j : ℕ) := ∫ z : Torus d, smooth j z ^ p ∂angular d

/-- The angular integral I in (35), finite when d > 2p. -/
def powerIntegral (d p : ℕ) := ∫ z : Torus d, (band z)⁻¹ ^ p ∂angular d

/-- Each finite approximant is integrable on the compact torus. -/
theorem smooth_power_integrable (d p j : ℕ) :
    Integrable (fun z => smooth j z ^ p) (angular d) :=
  ((smooth_continuous d j).pow p).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Angular means are monotone in the dyadic resolution. -/
theorem powerMean_mono (d p : ℕ) [NeZero d] : Monotone (powerMean d p) := by
  intro i j hij
  exact integral_mono_ae (smooth_power_integrable d p i) (smooth_power_integrable d p j)
    ((band_ae_pos d).mono (fun z h =>
      pow_le_pow_left₀ (smooth_nonneg _ _) (smooth_mono h hij) p))

variable [NeZero n] [NeZero d]

/-- No Fourier aliasing occurs when the period exceeds the bandwidth after
taking the pth power. -/
theorem powerMean_exact (h : 2^j * (d*p) < n) :
    powerMean d p j = ((n:ℝ)^d)⁻¹ * ∑ m : V n d, smooth j (point m) ^ p := by
  have hh : Limited (2^j*(d*p)) (fun z : Torus d => ((smooth j z ^ p : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_pow,← Nat.mul_assoc]
    exact (limited_exact (d:=d) j).pow p
  have he := hh.average h
  rw [grid,integral_complex_ofReal] at he
  apply Complex.ofReal_injective
  rw [powerMean,← he,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_natCast]

/-- Isolate the value at the excluded origin in exact quadrature. -/
theorem powerMean_split (h : 2^j*(d*p) < n) :
    (n:ℝ)^d * powerMean d p j =
      smooth j (point (0 : V n d)) ^ p + ∑ m ∈ rest n d, smooth j (point m) ^ p := by
  rw [powerMean_exact h,mul_inv_cancel_left₀ (volume_pos n d).ne',
    ← add_sum_erase _ _ (mem_univ 0),rest]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
