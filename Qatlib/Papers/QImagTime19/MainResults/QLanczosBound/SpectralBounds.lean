/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.SpectralPerturb
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral support and the Rayleigh quotient

These estimates allow ordered comparison of the physical QLanczos
roots with the energy levels of the full Hamiltonian. All indices
in the public level list include multiplicity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.SpectralBounds

open Module
open scoped InnerProductSpace ComplexConjugate
open Qatlib.Foundations.MatrixAlgebra.SpectralPerturb.PhaseResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {A : E →ₗ[ℂ] E}

/-- Energy levels in increasing order, including repeated eigenvalues. -/
def level (hA : A.IsSymmetric) (k : Fin (finrank ℂ E)) : ℝ :=
  hA.eigenvalues rfl k.rev

/-- The level list starts at the bottom of the spectrum. -/
theorem monotone_level (hA : A.IsSymmetric) : Monotone (level hA) :=
  fun _ _ h => hA.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr h)

/-- Rayleigh quotient using the linear-map form of the compressed Hamiltonian. -/
def quotient (A : E →ₗ[ℂ] E) (x : E) : ℝ := RCLike.re ⟪A x,x⟫_ℂ / ‖x‖^2

/-- The energy quadratic form is a sum of spectral weights. -/
theorem energy_sum (hA : A.IsSymmetric) (x : E) :
    RCLike.re ⟪A x,x⟫_ℂ =
      ∑ i, hA.eigenvalues rfl i * ‖(hA.eigenvectorBasis rfl).repr x i‖^2 := by
  rw [inner_re_symm, ← (hA.eigenvectorBasis rfl).repr.inner_map_map,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  change Complex.re _ = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hA.eigenvectorBasis_apply_self_apply, Pi.star_apply, mul_assoc, Complex.star_def,
    Complex.mul_conj',← Complex.ofReal_pow]
  change ((hA.eigenvalues rfl i : ℂ) * (↑(‖(hA.eigenvectorBasis rfl).repr x i‖^2) : ℂ)).re = _
  rw [← Complex.ofReal_mul,Complex.ofReal_re]

/-- An upper bound on every occupied level bounds the Rayleigh quotient. -/
theorem quotient_le (hA : A.IsSymmetric) {x : E} (hx : x ≠ 0) {a : ℝ}
    (h : ∀ i, (hA.eigenvectorBasis rfl).repr x i ≠ 0 → hA.eigenvalues rfl i ≤ a) :
    quotient A x ≤ a := by
  rw [quotient,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) _),
    energy_sum hA,← repr_norm_sum (hA.eigenvectorBasis rfl) x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (hA.eigenvectorBasis rfl).repr x i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

/-- A lower bound on every occupied level also bounds the Rayleigh quotient. -/
theorem le_quotient (hA : A.IsSymmetric) {x : E} (hx : x ≠ 0) {a : ℝ}
    (h : ∀ i, (hA.eigenvectorBasis rfl).repr x i ≠ 0 → a ≤ hA.eigenvalues rfl i) :
    a ≤ quotient A x := by
  rw [quotient,le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) _),
    energy_sum hA,← repr_norm_sum (hA.eigenvectorBasis rfl) x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (hA.eigenvectorBasis rfl).repr x i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

/-- A residual controls the distance to some actual eigenvalue, with no
promise of which one unless independent spectral information is available. -/
theorem near_level (hA : A.IsSymmetric) {x : E} (hx : x ≠ 0) (μ : ℝ) :
    ∃ i, |level hA i - μ| ≤ ‖A x - (μ:ℂ) • x‖ / ‖x‖ := by
  have hp := Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := E) |>.mpr ⟨x,hx⟩
  have he : (Finset.univ : Finset (Fin (finrank ℂ E))).Nonempty :=
    ⟨⟨0,hp⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => |hA.eigenvalues rfl i - μ|) he
  refine ⟨i.rev,?_⟩
  rw [level,Fin.rev_rev,le_div_iff₀ (norm_pos_iff.mpr hx),
    ← sq_le_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _),mul_pow,
    residual_norm_sq (hA.eigenvectorBasis rfl) A (hA.eigenvalues rfl)
      (hA.apply_eigenvectorBasis rfl),← repr_norm_sum (hA.eigenvectorBasis rfl) x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hi j hj) 2

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.SpectralBounds
