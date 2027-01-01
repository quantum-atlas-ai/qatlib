/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Degrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite computation of each regularized continuum mean

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

def approxMean (d j : ℕ) := ∫ z : Torus d, smooth j z ∂angular d

theorem smooth_continuous (d j : ℕ) : Continuous (smooth (d := d) j) := by
  simpa only [Function.comp_def,Complex.ofReal_re] using
    Complex.continuous_re.comp (limited_smooth d j).continuous

theorem smooth_integrable (d j : ℕ) : Integrable (smooth j) (angular d) :=
  (smooth_continuous d j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem approxMean_exact [NeZero n] {j : ℕ} (h : 2^j * (d+1) < n) :
    approxMean d j = ((n : ℝ)^d)⁻¹ * ∑ m : V n d, smooth j (point m) := by
  have he := (limited_smooth d j).average h
  rw [grid,integral_complex_ofReal] at he
  apply Complex.ofReal_injective
  rw [approxMean,← he,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_natCast]

theorem approxMean_monotone (d : ℕ) [NeZero d] : Monotone (approxMean d) := by
  intro i j hij
  exact integral_mono_ae (smooth_integrable d i) (smooth_integrable d j)
    ((band_ae_pos d).mono (fun _ h => smooth_mono h hij))

theorem approxMean_nonneg (d j : ℕ) : 0 ≤ approxMean d j :=
  integral_nonneg (smooth_nonneg j)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
