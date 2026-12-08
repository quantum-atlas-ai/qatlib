/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AffineHSP02.MainResults.TwoQuadrature
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# Hadamard and phase-adjusted readout of the selected pair

The physical transform keeps the conditional probability law independent
of the global phase of the selected representation column.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.AffineHSP02.MainResults

namespace Qatlib.Papers.AffineHSP02.MainResults

/-- The positive or negative output of a Hadamard, after the optional
quarter phase on the second amplitude of a two-component state. -/
noncomputable def quadratureOutput (ψ : Bool → ℂ) (q : Bool × Bool) : ℂ :=
  (ψ false + (if q.2 then (1 : ℂ) else -1) *
    (if q.1 then (1 : ℂ) else -Complex.I) * ψ true) / (Real.sqrt 2 : ℂ)

/-- The physical Hadamard readout on the phase pair gives the cosine
and sine quadrature probabilities, including independent fair basis choice. -/
theorem quadrature_output_probability (p : ℕ) (m b : ℤ) (global : ℝ)
    (q : Bool × Bool) :
    let ψ : Bool → ℂ := fun s =>
      Complex.exp (((global + (if s then phase p m b else 0) : ℝ) : ℂ) * Complex.I) /
        (Real.sqrt 2 : ℂ)
    ‖quadratureOutput ψ q‖ ^ 2 / 2 = measProb p m b q := by
  let θ := phase p m b
  let a := Complex.exp ((global : ℂ) * Complex.I)
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let t : ℂ := (if q.2 then (1 : ℂ) else -1) *
    (if q.1 then (1 : ℂ) else -Complex.I)
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I global
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hp : Complex.exp (((global + θ : ℝ) : ℂ) * Complex.I) = a * z := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  let ψ : Bool → ℂ := fun s =>
    Complex.exp (((global + (if s then θ else 0) : ℝ) : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)
  change ‖quadratureOutput ψ q‖ ^ 2 / 2 = _
  have hψ₀ : ψ false = a / (Real.sqrt 2 : ℂ) := by simp [ψ, a]
  have hψ₁ : ψ true = (a * z) / (Real.sqrt 2 : ℂ) := by simp only [ψ, ite_true, hp]
  have hout : quadratureOutput ψ q = a * (1 + t*z) / 2 := by
    rw [quadratureOutput, hψ₀, hψ₁]
    change (a / (Real.sqrt 2 : ℂ) + t * ((a*z) / (Real.sqrt 2 : ℂ))) /
      (Real.sqrt 2 : ℂ) = _
    rw [← mul_div_assoc, ← add_div, div_div, ← sq, hs]
    congr 1
    ring
  rw [hout, Complex.norm_div, Complex.norm_mul, ha, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    div_pow, Complex.sq_norm, Complex.normSq_add]
  have hz₂ : Complex.normSq z = 1 := by
    rw [← Complex.sq_norm, hz, one_pow]
  have htz : Complex.normSq (t * z) = 1 := by
    rw [Complex.normSq_mul, hz₂, mul_one]
    rcases q with ⟨b₀,b₁⟩
    cases b₀ <;> cases b₁ <;> simp [t]
  rw [Complex.normSq_one, htz]
  have hc : z.re = Real.cos (phase p m b) := Complex.exp_ofReal_mul_I_re θ
  have hi : z.im = Real.sin (phase p m b) := Complex.exp_ofReal_mul_I_im θ
  rcases q with ⟨q₀,q₁⟩
  cases q₀ <;> cases q₁ <;>
    simp [t, measProb, xPlus, xMinus, yPlus, yMinus, Complex.mul_re] <;>
    (first | rw [hc] | rw [hi]) <;> ring

end Qatlib.Papers.AffineHSP02.MainResults
