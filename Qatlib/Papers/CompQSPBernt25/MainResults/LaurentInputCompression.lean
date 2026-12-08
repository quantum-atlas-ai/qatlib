/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CompQSPBernt25.MainResults.RealLaurentSynthesis
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Compressing the real Laurent input for QSP

[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2),
Appendix A.1, Theorem 6. The real Laurent signal's degree is the largest
absolute exponent in its support, as in Haah, Definition 3. Matching parity
makes the compressed ordinary polynomial well defined. The unit-circle bound
on the signal is used to construct the complementary polynomial in (A.10).
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Polynomial Matrix
open scoped BigOperators

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- The degree of a real Laurent signal in the QSP convention is the
maximum absolute exponent in its support. -/
def sourceLaurentDegree (F : LaurentPolynomial ℝ) : ℕ :=
  F.coeff.support.sup Int.natAbs

/-- The parity condition and two-sided degree bound make the compressed index
a natural number at most `d`, with the required original exponent. -/
private theorem compressed_exponent (k : ℤ) (d : ℕ) (hdeg : k.natAbs ≤ d)
    (hpar : k % 2 = (d : ℤ) % 2) :
    let i := ((k + (d : ℤ)) / 2).toNat
    i ≤ d ∧ -(d : ℤ) + (2 * i : ℤ) = k := by
  dsimp only
  omega

/-- The ordinary polynomial encoding `F(z) = z^(-d) P(z²)`. Each supported
exponent `k` contributes to index `(k+d)/2`. -/
def compressRealLaurent (F : LaurentPolynomial ℝ) (d : ℕ) : ℝ[X] :=
  ∑ k ∈ F.coeff.support, C (F.coeff k) * X^((k + (d : ℤ)) / 2).toNat

/-- A Laurent polynomial is the finite sum of the monomials in its support. -/
private theorem real_laurent_eq_sum (F : LaurentPolynomial ℝ) :
    F = ∑ k ∈ F.coeff.support, LaurentPolynomial.C (F.coeff k) * LaurentPolynomial.T k := by
  apply LaurentPolynomial.ext
  intro k
  simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _h hj
    simp [hj]
  · intro hk
    have hz := Finsupp.notMem_support_iff.mp hk
    simp [hz]

/-- Every Laurent polynomial with the source support bound and parity is
recovered exactly by compressing and then re-encoding its coefficients. Its
compressed ordinary polynomial has degree at most `d`. -/
theorem compress_real_laurent_correct (F : LaurentPolynomial ℝ) (d : ℕ)
    (hdeg : sourceLaurentDegree F ≤ d)
    (hpar : ∀ k ∈ F.coeff.support, k % 2 = (d : ℤ) % 2) :
    (compressRealLaurent F d).natDegree ≤ d ∧
      encodeSourceRealLaurent (compressRealLaurent F d) d = F := by
  have hex (k : ℤ) (hk : k ∈ F.coeff.support) :=
    compressed_exponent k d
      ((Finset.le_sup (f := Int.natAbs) hk).trans hdeg) (hpar k hk)
  constructor
  · unfold compressRealLaurent
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (hex k hk).1)
  · calc
      encodeSourceRealLaurent (compressRealLaurent F d) d =
          ∑ k ∈ F.coeff.support, LaurentPolynomial.C (F.coeff k) * LaurentPolynomial.T k := by
        unfold encodeSourceRealLaurent compressRealLaurent
        rw [Polynomial.sum_comp, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul, Polynomial.toLaurent_C_mul_X_pow]
        rw [← mul_assoc, mul_comm (LaurentPolynomial.T _), mul_assoc, ← LaurentPolynomial.T_add]
        push_cast
        rw [(hex k hk).2]
      _ = F := (real_laurent_eq_sum F).symm

/-- The bounded-input form of Appendix A.1, Theorem 6, for an arbitrary
real Laurent input of positive source degree `d` and parity `d mod 2`.
The word has `d` signal layers and realizes both (A.10) and (A.11). -/
theorem exists_source_laurent_qsp_of_support (F : LaurentPolynomial ℝ) (d : ℕ)
    (_hd : 0 < d) (hdeg : sourceLaurentDegree F = d)
    (hpar : ∀ k ∈ F.coeff.support, k % 2 = (d : ℤ) % 2)
    (hb : ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → ‖evalSourceRealLaurent F z‖ ≤ 1) :
    ∃ G : LaurentPolynomial ℝ, ∃ θ₀ ∈ Set.Ioc (-Real.pi) Real.pi,
      ∃ phases : List ℝ,
        phases.length = d ∧ (∀ θ ∈ phases, θ ∈ Set.Ioc (-Real.pi) Real.pi) ∧
        ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 →
          ‖evalSourceRealLaurent F z‖^2 + ‖evalSourceRealLaurent G z‖^2 = 1 ∧
          sourceLaurentQspWord z θ₀ phases =
            !![evalSourceRealLaurent F z, Complex.I * evalSourceRealLaurent G z;
               Complex.I * evalSourceRealLaurent G z⁻¹, evalSourceRealLaurent F z⁻¹] := by
  obtain ⟨hR, he⟩ := compress_real_laurent_correct F d hdeg.le hpar
  let R := compressRealLaurent F d
  let P := R.map Complex.ofRealHom
  have hdegP : P.natDegree ≤ d := (natDegree_map_le).trans hR
  have hreal : P.map (starRingEnd ℂ) = P := by
    ext k
    simp only [P, coeff_map]
    exact Complex.conj_ofReal _
  have heval (z : ℂˣ) :
      evalSourceRealLaurent F z = ((z : ℂ)⁻¹)^d * P.eval ((z : ℂ)^2) := by
    rw [← he, eval_encode_source_real_laurent]
  have hPb (u : ℂ) (hu : ‖u‖ = 1) : ‖P.eval u‖ ≤ 1 := by
    obtain ⟨z, hz₂⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by decide)
    have hz : ‖z‖ = 1 := by
      have hzsq : ‖z‖^2 = 1 := by rw [← norm_pow, hz₂, hu]
      nlinarith [norm_nonneg z]
    have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    let w := Units.mk0 z hz₀
    have hw := hb w hz
    rw [heval w] at hw
    change ‖z⁻¹^d * P.eval (z^2)‖ ≤ 1 at hw
    simpa only [norm_mul, norm_pow, norm_inv, hz₂, hz, inv_one, one_pow, one_mul] using hw
  obtain ⟨G, θ₀, hθ₀, phases, hlen, hph, hword⟩ :=
    exists_source_laurent_qsp_word P d hreal hdegP hPb
  refine ⟨G, θ₀, hθ₀, phases, hlen, hph, fun z hz => ?_⟩
  have hh := hword z hz
  dsimp only at hh
  have hi : evalSourceRealLaurent F z⁻¹ = (z : ℂ)^d * P.eval (((z : ℂ)⁻¹)^2) := by
    rw [heval, Units.val_inv_eq_inv_val, inv_inv]
  rwa [← heval z, ← hi] at hh

end Qatlib.Papers.CompQSPBernt25.MainResults
