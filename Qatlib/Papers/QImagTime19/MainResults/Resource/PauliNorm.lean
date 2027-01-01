/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PauliFit
public import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The coefficient norm controls the fitted Hamiltonian

The full Pauli synthesis is a linear bijection. For a Hermitian
generator its real coefficients have squared Euclidean norm equal
to its squared Frobenius norm divided by the dimension. Thus the
minimum-norm dense solution can be compared with a bounded
solution of the same singular normal equations.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.PauliNorm

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open LocalSolver.PauliFit PauliTable FitDirection

variable {N : ℕ} (T : Finset (Fin N))

/-- The complex synthesis map, before restricting to real coefficients. -/
def assemble : (Label T → ℂ) →ₗ[ℂ] Matrix (T → Bool) (T → Bool) ℂ where
  toFun a := ∑ w, a w • test T w
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]

/-- Completeness implies uniqueness because the two spaces have the
same finite dimension. -/
theorem injective : Function.Injective (assemble T) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mpr
  · intro A
    exact ⟨fun w => (1/2 : ℂ)^T.card * moments T A w,recovery T A⟩
  · rw [Module.finrank_pi, entries, Module.finrank_matrix, Module.finrank_self, mul_one,
      LatticeSupport.marginal_size, ← mul_pow]
    rfl

theorem inverse (a : Label T → ℝ) :
    coefficients T (generator (test T) a) = a := by
  have h := expansion T (generator_hermitian (hermitian T) a)
  have he := injective T (a₁ := fun i => (coefficients T (generator (test T) a) i : ℂ))
    (a₂ := fun i => (a i : ℂ)) h
  exact funext fun i => Complex.ofReal_injective (congrFun he i)

/-- Convert real coefficients back to the trace moments in the
normalization of the original Pauli signals. -/
theorem moment (a : Label T → ℝ) (w : Label T) :
    (moments T (generator (test T) a) w).re = 2^T.card * a w := by
  have hc := congrFun (inverse T a) w
  unfold coefficients at hc
  have he : ((1/2 : ℂ)^T.card * moments T (generator (test T) a) w).re =
      (1/2 : ℝ)^T.card * (moments T (generator (test T) a) w).re := by
    rw [show (1/2 : ℂ)^T.card = (((1/2 : ℝ)^T.card : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [he] at hc
  rw [← hc, ← mul_assoc, ← mul_pow]
  norm_num

/-- Parseval identity for the generator on the specified physical qubits. -/
theorem identity (a : Label T → ℝ) :
    spectralFrobenius (generator (test T) a) ^ 2 = 2 ^ T.card * ∑ w, (a w)^2 := by
  let A := generator (test T) a
  have h : A.IsHermitian := generator_hermitian (hermitian T) a
  rw [spectralFrobenius_sq_trace, h.eq]
  change ((∑ w, (a w : ℂ) • test T w) * A).trace.re = _
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change a w * (moments T (generator (test T) a) w).re = _
  rw [moment]
  ring

/-- A real coefficient comparison transfers to a bound on the
operator norm of the new generator. -/
theorem comparison (a : Label T → ℝ) {A : Matrix (T → Bool) (T → Bool) ℂ}
    (hA : A.IsHermitian) (ha : ∑ w, (a w)^2 ≤ ∑ w, (coefficients T A w)^2) :
    ‖generator (test T) a‖ ≤ spectralFrobenius A := by
  refine (spectral_operator_norm_le_frobenius _).trans ?_
  apply le_of_sq_le_sq _ (spectralFrobenius_nonneg _)
  have h := identity T (coefficients T A)
  rw [expansion T hA] at h
  rw [h, identity]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

end Qatlib.Papers.QImagTime19.MainResults.Resource.PauliNorm
