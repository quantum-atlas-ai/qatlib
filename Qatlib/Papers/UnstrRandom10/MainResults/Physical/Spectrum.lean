/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.StoquasticVariational
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real orthonormal modes and the full spectral sum

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


/-- Amplitudes of the eigenvectors in the computational basis. -/
def mode (h : H.IsHermitian) (i : V) : V → ℝ := ⇑(h.eigenvectorBasis i)

omit [DecidableEq V] in
/-- Symmetry moves a real matrix between the two sides of the form. -/
theorem move (h : H.IsHermitian) (x y : V → ℝ) :
    x ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H *ᵥ x) := by
  have e := Matrix.dotProduct_transpose_mulVec H x y
  rwa [h.isSymm.eq] at e

/-- The mode is an actual eigenvector with the listed level. -/
theorem mode_action (h : H.IsHermitian) (i : V) :
    H *ᵥ mode h i = h.eigenvalues i • mode h i :=
  h.mulVec_eigenvectorBasis i

/-- Orthogonality includes degenerate levels. -/
theorem mode_inner (h : H.IsHermitian) (i j : V) :
    mode h i ⬝ᵥ mode h j = if i = j then 1 else 0 := by
  have e := (orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal) j i
  simpa only [mode,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,eq_comm] using e

/-- Every real vector decomposes over these amplitudes. -/
theorem mode_sum (h : H.IsHermitian) (x y : V → ℝ) :
    (∑ i, (mode h i ⬝ᵥ x) * (y ⬝ᵥ mode h i)) = y ⬝ᵥ x := by
  have e := h.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa only [mode,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,WithLp.ofLp_toLp] using e

/-- Conservation of the squared norm under the orthogonal change of basis. -/
theorem mode_mass (h : H.IsHermitian) (x : V → ℝ) :
    (∑ i, (x ⬝ᵥ mode h i)^2) = x ⬝ᵥ x := by
  rw [← mode_sum h x x]
  apply Finset.sum_congr rfl
  intro i _
  rw [sq,dotProduct_comm (mode h i) x]

/-- The Rayleigh numerator with its exact spectral weights. -/
theorem mode_energy (h : H.IsHermitian) (x : V → ℝ) :
    (∑ i, h.eigenvalues i * (x ⬝ᵥ mode h i)^2) = qform H x := by
  rw [qform,← mode_sum h (H *ᵥ x) x]
  apply Finset.sum_congr rfl
  intro i _
  rw [move h,mode_action,dotProduct_smul,smul_eq_mul]
  ring

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
