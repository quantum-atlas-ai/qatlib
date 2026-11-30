/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSpectralHess24.MainResults.Core.Model
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum

/-!
# Exact spectral filtering of radial polynomials

[ZhangShao2024SpectralHess], Theorem 3.1
([arXiv:2407.03833v2](https://arxiv.org/html/2407.03833v2#S3)).
The root-of-unity average cancels every monomial of degree below the sample
count except the linear one. For a polynomial restriction along the input
direction, this gives the linear coefficient exactly.
-/

@[expose] public section

open scoped BigOperators
open Qatlib.Papers.QSpectralHess24.MainResults.Core

namespace Qatlib.Papers.QSpectralHess24.MainResults

/-- The paper's negatively oriented root is primitive at every positive sample count. -/
theorem spectral_omega_primitive (N : ℕ) (hN : 0 < N) : IsPrimitiveRoot (omega N) N := by
  rw [omega, neg_div, Complex.exp_neg]
  exact (Complex.isPrimitiveRoot_exp N hN.ne').inv

/-- In a complete period of a root of unity, the power sum vanishes unless the root is one. -/
private theorem root_period_sum (w : ℂ) (N : ℕ) (hw : w ^ N = 1) :
    (∑ k ∈ Finset.range N, w ^ k) = if w = 1 then (N : ℂ) else 0 := by
  by_cases h : w = 1
  · simp [h]
  · rw [ite_eq_right h]
    have hprod := geom_sum_mul w N
    rw [hw, sub_self] at hprod
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr h)

/-- For degrees below the sample count, the spectral weights select exactly degree one. -/
theorem weighted_monomial_sum {N j : ℕ} (hN : 1 < N) (hj : j < N) :
    (∑ k ∈ Finset.range N, (omega N)⁻¹ ^ k * ((omega N) ^ k) ^ j) =
      if j = 1 then (N : ℂ) else 0 := by
  have hroot := spectral_omega_primitive N (by omega)
  have hzero : omega N ≠ 0 := hroot.ne_zero (by omega)
  let w := (omega N)⁻¹ * (omega N) ^ j
  have hw : w ^ N = 1 := by
    dsimp only [w]
    rw [mul_pow, inv_pow, hroot.pow_eq_one, ← pow_mul, Nat.mul_comm j N,
      pow_mul, hroot.pow_eq_one]
    simp
  have hsum : (∑ k ∈ Finset.range N, (omega N)⁻¹ ^ k * ((omega N) ^ k) ^ j) =
      ∑ k ∈ Finset.range N, w ^ k := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [w]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k j]
  rw [hsum, root_period_sum w N hw]
  by_cases h1 : j = 1
  · subst j
    simp [w, hzero]
  · rw [ite_eq_right h1]
    have hne : w ≠ 1 := by
      cases j with
      | zero => simpa [w] using hroot.ne_one hN
      | succ j =>
        have hform : w = (omega N) ^ j := by
          simp [w, pow_succ', hzero]
        rw [hform]
        intro he
        exact (not_le_of_gt (show j < N by omega))
          (Nat.le_of_dvd (by omega) ((hroot.pow_eq_one_iff_dvd j).mp he))
    rw [ite_eq_right hne]

/-- The paper's spectral filter recovers the linear term of a radial polynomial
with fewer degrees than sample points, at any nonzero radius. -/
theorem spectral_filter_radial_polynomial {d N M : ℕ} (hM : 1 < M) (hMN : M ≤ N)
    {δ : ℝ} (hδ : δ ≠ 0) (f : (Fin d → ℂ) → ℂ) (x : Fin d → ℝ)
    (coeff : ℕ → ℂ)
    (hline : ∀ z : ℂ, f (fun i => z * (x i : ℂ)) =
      ∑ j ∈ Finset.range M, coeff j * z ^ j) :
    spectralFilter N δ f x = coeff 1 := by
  have hN : 1 < N := hM.trans_le hMN
  have hterm (j : ℕ) :
      (∑ k ∈ Finset.range N, (omega N)⁻¹ ^ k * (coeff j * ((δ : ℂ) * (omega N) ^ k) ^ j)) =
      (coeff j * (δ : ℂ) ^ j) *
        ∑ k ∈ Finset.range N, (omega N)⁻¹ ^ k * ((omega N) ^ k) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow]
    ring
  have hsum : (∑ k ∈ Finset.range N,
      (omega N)⁻¹ ^ k * f (fun i => (δ : ℂ) * (omega N) ^ k * (x i : ℂ))) =
      coeff 1 * (δ : ℂ) * (N : ℂ) := by
    simp_rw [hline, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hterm]
    rw [Finset.sum_eq_single 1]
    · rw [weighted_monomial_sum hN hN]
      simp
    · intro j hj hj1
      rw [weighted_monomial_sum hN ((Finset.mem_range.mp hj).trans_le hMN), ite_eq_right hj1,
        mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr hM)).elim
  rw [spectralFilter, hsum]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
  field_simp [hn, hd]

end Qatlib.Papers.QSpectralHess24.MainResults
