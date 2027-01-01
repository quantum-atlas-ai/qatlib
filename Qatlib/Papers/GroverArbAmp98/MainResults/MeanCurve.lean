/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair
import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# Mean amplitudes in trigonometric coordinates

Equations (7)–(10) and (17) of arXiv:quant-ph/9807027v2.
When both rotating components are nonzero, choose a consistent
logarithm for each, which fixes both signs of the sine and cosine
representation. The probability formula by itself needs no division
by an amplitude and remains valid when either component vanishes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroverArbAmp98.MainResults.MeanCurve

open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
open Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair
open Qatlib.Papers.GroverArbAmp98.MainResults.TwoMeasurements

variable {r m : ℕ}

/-- The relative semiaxis scale, with the square root from the fixed original. -/
def stretch (r m : ℕ) : ℝ := Real.sqrt ((m : ℝ) / r)

/-- The two rotating components encode the complex squares of the two means. -/
theorem product_means (hm : 1 ≤ m) (x : Amps r m) :
    (m : ℂ) * (fplus x * fminus x) =
      (m : ℂ) * lbar x 0 ^ 2 + (r : ℂ) * kbar x 0 ^ 2 := by
  rw [fplus, fminus, lbar_zero, kbar_zero, ← sq_sub_sq]
  rw [mul_pow, mul_pow, Complex.I_sq]
  linear_combination (ampAvg x.1) ^ 2 * m_mul_sC_sq r m hm

/-- The oscillation amplitude from Equation (17) agrees with the
norm used in the compiled orbit, even in the zero-component cases. -/
theorem contrast_means (hm : 1 ≤ m) (x : Amps r m) :
    DeltaP x = ‖(m : ℂ) * lbar x 0 ^ 2 + (r : ℂ) * kbar x 0 ^ 2‖ / 2 := by
  rw [← product_means hm x]
  unfold DeltaP hC
  rw [norm_mul, norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Complex.norm_natCast]
  ring

/-- A compatible choice of the complex amplitude and phase, avoiding an
independent square-root branch in the two equations. -/
def coordinates (x : Amps r m) (a φ : ℂ) : Prop :=
  fplus x = a * Complex.exp (φ * Complex.I) ∧
    fminus x = a * Complex.exp (-φ * Complex.I)

/-- Both logarithms may be chosen on their principal branches. -/
theorem parameters (x : Amps r m) (hp : fplus x ≠ 0) (hm : fminus x ≠ 0) :
    ∃ a φ : ℂ, a ≠ 0 ∧ coordinates x a φ := by
  let p := Complex.log (fplus x)
  let q := Complex.log (fminus x)
  let φ := ((q - p) / 2) * Complex.I
  refine ⟨Complex.exp ((p + q) / 2), φ, Complex.exp_ne_zero _, ?_⟩
  have he : φ * Complex.I = (p - q) / 2 := by
    rw [show φ = (q - p) / 2 * Complex.I from rfl, mul_assoc, Complex.I_mul_I]
    ring
  constructor
  · rw [← Complex.exp_add, he, show (p + q) / 2 + (p - q) / 2 = p by ring]
    exact (Complex.exp_log hp).symm
  · rw [← Complex.exp_add, neg_mul, he, show (p + q) / 2 + -((p - q) / 2) = q by ring]
    exact (Complex.exp_log hm).symm

/-- These parameters satisfy both scalar equations in the source. -/
theorem source_parameters {x : Amps r m} {a φ : ℂ} (ha : a ≠ 0) (he : coordinates x a φ) :
    a ^ 2 = fplus x * fminus x ∧
      Complex.exp (2 * Complex.I * φ) = fplus x / fminus x := by
  rw [he.1, he.2, neg_mul, Complex.exp_neg]
  have hn := Complex.exp_ne_zero (φ * Complex.I)
  rw [show 2 * Complex.I * φ = φ * Complex.I + φ * Complex.I by ring, Complex.exp_add]
  constructor <;> field_simp

private theorem kappa_scale (r m : ℕ) :
    kappaC r m = -Complex.I * (stretch r m : ℂ) / 2 := by
  have h : Real.sqrt ((m : ℝ) / (4 * r)) = stretch r m / 2 := by
    rw [stretch, show (m : ℝ) / (4 * r) = ((m : ℝ) / r) / 4 by ring,
      Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [kappaC, h, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Equations (9) and (10) on the actual discrete orbit. -/
theorem means (hr : 1 ≤ r) (hm : 1 ≤ m) {x : Amps r m}
    {a φ : ℂ} (he : coordinates x a φ) (t : ℕ) :
    let z := (t : ℂ) * (omega r m : ℂ) + φ
    kbar x t = (stretch r m : ℂ) * a * Complex.sin z ∧
      lbar x t = a * Complex.cos z := by
  intro z
  have hp : rot r m t * fplus x = a * Complex.exp (z * Complex.I) := by
    rw [he.1, rot, show z * Complex.I = t * (omega r m : ℂ) * Complex.I + φ * Complex.I by
      unfold z; ring, Complex.exp_add]
    ring
  have hq : rotNeg r m t * fminus x = a * Complex.exp (-z * Complex.I) := by
    rw [he.2, rotNeg, show -z * Complex.I = -(t * (omega r m : ℂ) * Complex.I) +
      -φ * Complex.I by unfold z; ring, Complex.exp_add]
    ring
  rw [kbar_closed hr hm, lbar_closed hr hm, hp, hq, kappa_scale, Complex.sin, Complex.cos]
  constructor <;> ring

/-- The logarithmic representation is unnecessary at a zero rotating
component. Every integer then has the same measured success. -/
theorem constant_case (hr : 1 ≤ r) (hm : 1 ≤ m) {x : Amps r m}
    (h : fplus x = 0 ∨ fminus x = 0) (t : ℕ) :
    DeltaP x = 0 ∧ read x t = Pav x ∧ Pav x = Pmax x := by
  have he : DeltaP x = 0 := by
    rcases h with h | h <;> simp [DeltaP, hC, h]
  rw [(read_cost hr hm x t).1, probMarked_eq_phase _ _ hr hm]
  simp [successAt, he, Pmax_eq]

end Qatlib.Papers.GroverArbAmp98.MainResults.MeanCurve
