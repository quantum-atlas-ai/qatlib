/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CompQSPBernt25.MainResults.ChebyshevLaurent
public import Qatlib.Papers.CompQSPBernt25.MainResults.RealLaurentSynthesis
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Real QSP from a bounded polynomial

[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2),
Appendix A.2, Theorem 7. The Chebyshev expansion of the input fixes both
diagonal entries of the realized matrix. A real Laurent complement determines
the off-diagonal entries of the same X-rotation word.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Polynomial Matrix

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- A real polynomial bounded by one on `[-1,1]` whose parity agrees with the
chosen degree bound `d` has a real Laurent complement and a source real-QSP
word containing exactly `d+1` phases in `(-π,π]`. The squared-modulus and
full matrix identities are (A.14) and (A.15). -/
theorem exists_real_qsp_chebyshev_phases (p : ℝ[X]) (d : ℕ)
    (hdeg : p.natDegree ≤ d)
    (hpar : ∀ x : ℝ, p.eval (-x) = (-1 : ℝ)^d * p.eval x)
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) :
    ∃ G : LaurentPolynomial ℝ, ∃ θ₀ ∈ Set.Ioc (-Real.pi) Real.pi,
      ∃ phases : List ℝ,
        phases.length = d ∧ (∀ θ ∈ phases, θ ∈ Set.Ioc (-Real.pi) Real.pi) ∧
        ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 →
          |p.eval (z : ℂ).re|^2 + ‖evalSourceRealLaurent G z‖^2 = 1 ∧
          sourceLaurentQspWord z θ₀ phases =
            !![Complex.ofReal (p.eval (z : ℂ).re), Complex.I * evalSourceRealLaurent G z;
               Complex.I * evalSourceRealLaurent G z⁻¹, Complex.ofReal (p.eval (z : ℂ).re)] := by
  obtain ⟨c, hcpar, hc⟩ := exists_chebyshev_parity_expansion p d hdeg hpar
  obtain ⟨hP, hdP⟩ := chebyshev_signal_polynomial_properties c d
  let P := chebyshevSignalPolynomial c d
  have he (z : ℂ) (hz : ‖z‖ = 1) :
      P.eval (z^2) = z^d * Complex.ofReal (p.eval z.re) :=
    chebyshev_signal_polynomial_eval p d c hcpar hc hz
  have hPb (u : ℂ) (hu : ‖u‖ = 1) : ‖P.eval u‖ ≤ 1 := by
    obtain ⟨z, hz₂⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by decide)
    have hz : ‖z‖ = 1 := by
      have hzsq : ‖z‖^2 = 1 := by rw [← norm_pow, hz₂, hu]
      nlinarith [norm_nonneg z]
    have hzr : z.re ∈ Set.Icc (-1 : ℝ) 1 := by
      have ha := Complex.abs_re_le_norm z
      rw [hz, abs_le] at ha
      exact ha
    rw [← hz₂, he z hz]
    simpa [hz] using hb z.re hzr
  obtain ⟨G, θ₀, hθ₀, phases, hlen, hph, hword⟩ :=
    exists_source_laurent_qsp_word P d hP hdP hPb
  refine ⟨G, θ₀, hθ₀, phases, hlen, hph, ?_⟩
  intro z hz
  have hz₀ : (z : ℂ) ≠ 0 := Units.ne_zero z
  have hi : ‖(z : ℂ)⁻¹‖ = 1 := by simp [hz]
  have hre : ((z : ℂ)⁻¹).re = (z : ℂ).re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hf : ((z : ℂ)⁻¹)^d * P.eval ((z : ℂ)^2) = Complex.ofReal (p.eval (z : ℂ).re) := by
    rw [he _ hz, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz₀, one_pow, one_mul]
  have hf' : (z : ℂ)^d * P.eval (((z : ℂ)⁻¹)^2) = Complex.ofReal (p.eval (z : ℂ).re) := by
    rw [he _ hi, hre, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz₀, one_pow, one_mul]
  have hh := hword z hz
  dsimp only at hh
  rw [hf, hf'] at hh
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hh

end Qatlib.Papers.CompQSPBernt25.MainResults
