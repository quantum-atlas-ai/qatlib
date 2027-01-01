/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable

@[expose] public section

/-!
# From errors in Pauli moments to the trace norm

For the unitary attaining trace norm duality, the squared moduli
of its normalized Pauli coefficients sum to one. Thus the square
of the trace error is bounded by the sum of the individual squared
moment errors. The reconstructed matrix need not be positive, or
even Hermitian.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.TableError

open Matrix
open PauliTable

variable {N : ℕ} (S : Finset (Fin N))

/-- Normalized Pauli coefficient of a test matrix. -/
def coeff (A : Matrix (S → Bool) (S → Bool) ℂ) (w : Label S) :=
  (1/2 : ℂ)^S.card * moments S A w

/-- Pairing a test with a reconstruction reduces to a scalar dot product. -/
theorem pairing (A : Matrix (S → Bool) (S → Bool) ℂ) (x : Label S → ℂ) :
    (A * reconstruct S x).trace = ∑ w, coeff S A w * x w := by
  rw [Matrix.trace_mul_comm, reconstruct, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, coeff, moments]
  ring

private theorem adjoint (A : Matrix (S → Bool) (S → Bool) ℂ) (w : Label S) :
    moments S Aᴴ w = star (moments S A w) := by
  rw [moments, moments, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    (hermitian S w).eq, Matrix.trace_mul_comm]

/-- Parseval identity in the normalization relevant to a unitary witness. -/
theorem parseval (U : Matrix.unitaryGroup (S → Bool) ℂ) :
    ∑ w, ‖coeff S U.val w‖ ^ 2 = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp U.property
  rw [Matrix.star_eq_conjTranspose] at hu
  have ht := pairing S U.val (moments S U.valᴴ)
  rw [recovery, hu, Matrix.trace_one, LatticeSupport.marginal_size] at ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  calc
    _ = (1/2 : ℂ)^S.card * ∑ w, coeff S U.val w * moments S U.valᴴ w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, adjoint, coeff,
        map_mul, map_pow]
      simp only [map_div₀, map_one, map_ofNat, Complex.star_def]
      ring
    _ = _ := by
      rw [← ht, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      norm_num

/-- Stability of reconstruction in the full trace norm. -/
theorem reconstruction (x : Label S → ℂ) :
    (reconstruct S x).traceNorm ^ 2 ≤ ∑ w, ‖x w‖ ^ 2 := by
  obtain ⟨U,hU⟩ := OutsideTest.optimum (reconstruct S x)
  have hp : (reconstruct S x).traceNorm ≤ ∑ w, ‖coeff S U.val w‖ * ‖x w‖ := by
    rw [← hU, pairing]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    simp_rw [norm_mul]
    exact le_rfl
  refine (pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) hp 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [parseval S U, one_mul]

/-- A squared-error certificate for the measured table suffices to
supply the local solver with trace norm precision. -/
theorem estimate (x : Label S → ℂ) (ρ : Matrix (S → Bool) (S → Bool) ℂ) :
    traceDist (reconstruct S x) ρ ^ 2 ≤ ∑ w, ‖x w - moments S ρ w‖ ^ 2 := by
  have he : reconstruct S (fun w => x w - moments S ρ w) = reconstruct S x - ρ := by
    conv => rhs; rhs; rw [← recovery S ρ]
    simp only [reconstruct, mul_sub, sub_smul, Finset.sum_sub_distrib]
  rw [traceDist, RegisterAlignment.same_norm, ← he]
  exact reconstruction S _

/-- A uniform moment tolerance δ entails a trace error of at most 2^q δ. -/
theorem uniform (x : Label S → ℂ) (ρ : Matrix (S → Bool) (S → Bool) ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ w, ‖x w - moments S ρ w‖ ≤ δ) :
    traceDist (reconstruct S x) ρ ≤ 2 ^ S.card * δ := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (estimate S x ρ).trans ?_
  calc
    _ ≤ ∑ _w : Label S, δ ^ 2 := Finset.sum_le_sum fun w _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h w) _
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, entries, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_pow, ← pow_mul, mul_comm S.card, pow_mul]
      norm_num

end Qatlib.Papers.QImagTime19.MainResults.Resource.TableError
