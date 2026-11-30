/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Product of spherical Gaussian basis functions

Prove the Gaussian product rule in [McCleanEtAl2014], Eqs. (7)–(12),
by completing the square on finite real coordinates. The exponent is
the sum of the two exponents, and the prefactor depends only on the
distance between their centers. The three-coordinate case is the spatial
spherical Gaussian used in the paper.

[Fixed preprint](https://arxiv.org/abs/1407.7863v1)
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.QChemistry14.SpatialModel

variable {I : Type*} [Fintype I]

/-- Squared Euclidean distance in a finite real coordinate system. -/
def distanceSq (x y : I → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- The exponent-weighted Gaussian product center. -/
noncomputable def productCenter (a b : ℝ) (A B : I → ℝ) : I → ℝ :=
  fun i => (a * A i + b * B i) / (a + b)

/-- An unnormalized spherical Gaussian. -/
noncomputable def sphericalGaussian (a : ℝ) (A x : I → ℝ) : ℝ :=
  Real.exp (-a * distanceSq x A)

/-- The product of two spherical Gaussians is a Gaussian at the weighted center. -/
theorem spherical_gaussian_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B x : I → ℝ) :
    sphericalGaussian a A x * sphericalGaussian b B x =
      Real.exp (-(a * b / (a + b)) * distanceSq A B) *
        sphericalGaussian (a + b) (productCenter a b A B) x := by
  have hs : a * distanceSq x A + b * distanceSq x B =
      (a * b / (a + b)) * distanceSq A B +
        (a + b) * distanceSq x (productCenter a b A B) := by
    simp only [distanceSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold productCenter
    field_simp [(add_pos ha hb).ne']
    ring
  simp only [sphericalGaussian, ← Real.exp_add]
  congr 1
  linarith

end Qatlib.Papers.QChemistry14.SpatialModel
