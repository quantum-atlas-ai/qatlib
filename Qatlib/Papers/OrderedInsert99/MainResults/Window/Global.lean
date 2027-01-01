/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Window.Equivalence
public import Qatlib.Papers.OrderedInsert99.MainResults.FejerRiesz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The reciprocal-conjugate factorization away from zero
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Window

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset Polynomial

variable {n k j : ℕ}



theorem outer (p : Fin n → ℂ) {z : ℂ} (hz : z ≠ 0) :
    matrixLaurent (gramOuter p) z =
      (laurentCoefficientPolynomial p).eval z *
      star ((laurentCoefficientPolynomial p).eval ((star z)⁻¹)) := by
  rw [matrixLaurent_eq_quadratic _ hz, laurentCoefficientPolynomial_eval,
    laurentCoefficientPolynomial_eval, star_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [gramOuter, Matrix.of_apply, zpow_neg, zpow_natCast, star_mul, star_pow,
    star_inv₀, star_star, inv_pow]
  ring

/-- Equality on the circle determines all finite Laurent coefficients, so the
same polynomial supplies the full reciprocal identity on the punctured plane. -/
theorem extend (q p : Fin n → ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → complexLaurentEval q z =
      (laurentCoefficientPolynomial p).eval z *
      star ((laurentCoefficientPolynomial p).eval ((star z)⁻¹)))
    (z : ℂ) (hz : z ≠ 0) :
    complexLaurentEval q z = (laurentCoefficientPolynomial p).eval z *
      star ((laurentCoefficientPolynomial p).eval ((star z)⁻¹)) := by
  have ht : ∀ w : ℂ, ‖w‖ = 1 → complexLaurentEval q w =
      ((‖(laurentCoefficientPolynomial p).eval w‖^2:ℝ):ℂ) := by
    intro w hw
    have hs : star w = w⁻¹ := (Complex.inv_eq_conj hw).symm
    rw [h w hw, hs, inv_inv, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [complexLaurentEval_eq_matrixLaurent_of_genTrace q _ (gramOuter_coeff_of_circle_factor q p ht),
    outer _ hz]

/-- Equation (4.24), including exact degree M and every nonzero input. -/
theorem fejer_riesz (M : ℕ) (q : Fin (M+1) → ℂ)
    (htop : q ⟨M, Nat.lt_succ_self M⟩ ≠ 0)
    (him : (q 0).im = 0)
    (hnonneg : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (complexLaurentEval q z).re) :
    ∃ P : Polynomial ℂ, P.natDegree = M ∧
      ∀ z : ℂ, z ≠ 0 → complexLaurentEval q z = P.eval z * star (P.eval ((star z)⁻¹)) := by
  obtain ⟨p, hd, h⟩ := fejer_riesz_factorization M q htop him hnonneg
  exact ⟨_, hd, extend q p h⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Window
