/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact quadrature for regularized inverse-square lattice moments

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


/-- The regularizer has degree at most d times the dyadic order.
Keeping the last unit of slack permits a common grid for two squares. -/
theorem limited_exact [NeZero d] (j : ℕ) :
    Limited (2^j * d) (fun z : Torus d => (smooth j z : ℂ)) := by
  have h : Limited (2^j*(d-1)) (fun z : Torus d =>
      ∑ i ∈ range d, (taper j (scaled z) : ℂ)^i) := by
    apply limited_sum (range d) (fun i z => (taper j (scaled z) : ℂ)^i)
    intro i hi
    exact ((limited_taper d j).pow i).widen
      (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_sub_one_of_lt (mem_range.mp hi)))
  simp only [smooth,regular,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow]
  have he : 2^j * d = 2^j + 2^j*(d-1) := by
    have hd := NeZero.pos d
    nth_rw 1 [show d = 1+(d-1) by omega]
    rw [Nat.mul_add,Nat.mul_one]
  rw [he]
  exact ((limited_quotient d j).mul h).scale _

/-- The smoothed inverse-square moment on the compact momentum torus. -/
def squareMean (d j : ℕ) := ∫ z : Torus d, smooth j z ^ 2 ∂angular d

/-- Angular inverse-square integral denoted I₂,d by the paper. -/
def continuumSecond (d : ℕ) := ∫ z : Torus d, (band z)⁻¹ ^ 2 ∂angular d

/-- Integrability of the finite trigonometric polynomial. -/
theorem smooth_sq_integrable (d j : ℕ) :
    Integrable (fun z => smooth j z ^ 2) (angular d) :=
  ((smooth_continuous d j).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- A sufficiently fine product grid integrates this square exactly. -/
theorem square_exact [NeZero n] [NeZero d] (h : 2^j * d * 2 < n) :
    squareMean d j = ((n:ℝ)^d)⁻¹ * ∑ m : V n d, smooth j (point m) ^ 2 := by
  have hh : Limited (2^j*d*2) (fun z : Torus d => ((smooth j z ^ 2 : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_pow]
    exact (limited_exact (d:=d) j).pow 2
  have he := hh.average h
  rw [grid,integral_complex_ofReal] at he
  apply Complex.ofReal_injective
  rw [squareMean,← he,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_natCast]

/-- The squared regularizers increase just as the unsquared ones do. -/
theorem square_monotone (d : ℕ) [NeZero d] : Monotone (squareMean d) := by
  intro i j hij
  exact integral_mono_ae (smooth_sq_integrable d i) (smooth_sq_integrable d j)
    ((band_ae_pos d).mono (fun z h =>
      pow_le_pow_left₀ (smooth_nonneg _ _) (smooth_mono h hij) 2))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
