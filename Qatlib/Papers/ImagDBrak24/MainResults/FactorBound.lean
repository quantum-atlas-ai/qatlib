/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.GroundFactor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A ground-phase correction to the DB-QITE derivative bound

The ground component in Eqs. (188)–(192) of arXiv:2412.04554v2
is retained as a phase with coefficient F. Only the remainder scales
with the infidelity. Pairing the two frequencies in each excited
coordinate avoids any need to differentiate a product at order zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.FactorBound

open Matrix GroundFactor
open scoped Matrix.Norms.L2Operator

/-- The pure ground-state phase and its successive derivatives. -/
def phase (n : ℕ) (t : ℝ) := Complex.I^n * Complex.exp ((t:ℂ)*Complex.I)

/-- Every derivative of the ground-state phase has modulus one. -/
theorem norm_phase (n : ℕ) (t : ℝ) : ‖phase n t‖ = 1 := by
  rw [phase, norm_mul, norm_pow, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_pow,
    one_mul]

private theorem differ {a b : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hd : ‖a-b‖ = 1) (n : ℕ) :
    ‖a^(n+1) - b^(n+1)‖ ≤ ((n:ℝ)+1)*R^n := by
  rw [← geom_sum₂_mul, norm_mul, hd, mul_one]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), R^n := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow, norm_pow]
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _)
        (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (by positivity)).trans_eq ?_
      rw [← pow_add, show i+(n+1-1-i) = n by have := Finset.mem_range.mp hi; omega]
    _ = _ := by simp

/-- A paired excited coordinate of the derivative retains one power
less of the radius on the original time interval. -/
theorem term_bound {R x t : ℝ} (hR : 1 ≤ R) (hx : x ∈ Set.Icc 0 R)
    (ht : |t| * R ≤ 1) (n : ℕ) :
    ‖term x (n+1) t‖ ≤ ((n:ℝ)+2)*R^n := by
  let a := Complex.I * ((1-x : ℝ):ℂ)
  let b := Complex.I * ((-x : ℝ):ℂ)
  have hr : 0 ≤ R := by linarith
  have ha : ‖a‖ ≤ R := by
    rw [show a = Complex.I * ((1-x : ℝ):ℂ) from rfl, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have hb : ‖b‖ ≤ R := by
    simpa [b, abs_of_nonneg hx.1] using hx.2
  have hd : a-b = Complex.I := by unfold a b; push_cast; ring
  have hq : ‖a-b‖ = 1 := by rw [hd,Complex.norm_I]
  have he : Complex.exp ((t:ℂ)*a) =
      Complex.exp ((t:ℂ)*Complex.I) * Complex.exp ((t:ℂ)*b) := by
    rw [← Complex.exp_add, ← mul_add, ← hd, sub_add_cancel]
  have hw : ‖Complex.exp ((t:ℂ)*b)‖ = 1 := by
    have h : (t:ℂ)*b = ((t*(-x):ℝ):ℂ)*Complex.I := by unfold b; push_cast; ring
    rw [h,Complex.norm_exp_ofReal_mul_I]
  have h₁ : ‖Complex.exp ((t:ℂ)*Complex.I) - 1‖ ≤ |t| := by
    rw [mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h₂ : term x (n+1) t =
      ((a^(n+1)-b^(n+1)) + a^(n+1)*(Complex.exp ((t:ℂ)*Complex.I)-1)) *
        Complex.exp ((t:ℂ)*b) := by
    change a^(n+1) * Complex.exp ((t:ℂ)*a) - b^(n+1) * Complex.exp ((t:ℂ)*b) = _
    rw [he]
    ring
  rw [h₂, norm_mul, hw, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow]
  have hh : ‖a‖^(n+1) * ‖Complex.exp ((t:ℂ)*Complex.I)-1‖ ≤ R^n := by
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _) h₁
      (norm_nonneg _) (by positivity)).trans ?_
    rw [pow_succ, mul_assoc, mul_comm R]
    exact mul_le_of_le_one_right (by positivity) ht
  refine (add_le_add (differ hr ha hb hq n) hh).trans_eq ?_
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {lam : ι → ℝ} {z : ι} {Δ : ℝ} {ψ : ι → ℂ}

/-- The ground coordinate removed in the sum of positive-order
characteristic derivatives must be restored for g. -/
theorem remainder (hg : DBQITEGround lam z Δ) (hψ : IsState ψ) {t : ℝ}
    (ht : |t| * ‖diagHam lam‖ ≤ 1) (n : ℕ) :
    ‖iteratedDeriv (n+1) (g lam ψ) t - (weight ψ z : ℂ) * phase (n+1) t‖ ≤
      (1-weight ψ z) * (((n:ℝ)+2)*‖diagHam lam‖^n) := by
  let f (i : ι) := (weight ψ i : ℂ) * term (lam i) (n+1) t
  have hz : f z = (weight ψ z : ℂ) * phase (n+1) t := by
    simp [f, hg.zero, term, mode, phase]
  have hm := Finset.sum_erase_add (s := Finset.univ) (f := weight ψ) (Finset.mem_univ z)
  rw [sum_weight,hψ] at hm
  rw [derivatives, expansion, ite_eq_right (Nat.succ_ne_zero n), zero_add]
  change ‖∑ i, f i - _‖ ≤ _
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ z), hz, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.univ.erase z, weight ψ i * (((n:ℝ)+2)*‖diagHam lam‖^n) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show f i = (weight ψ i : ℂ) * term (lam i) (n+1) t from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (weight_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (term_bound hg.radius (hg.band i) ht n)
        (weight_nonneg _ _)
    _ = _ := by rw [← Finset.sum_mul, eq_sub_of_add_eq hm]

/-- A valid replacement for Eq. (192), including its missing ground term. -/
theorem corrected (hg : DBQITEGround lam z Δ) (hψ : IsState ψ) {t : ℝ}
    (ht : |t| * ‖diagHam lam‖ ≤ 1) (n : ℕ) :
    ‖iteratedDeriv (n+1) (g lam ψ) t‖ ≤
      weight ψ z + (1-weight ψ z) * (((n:ℝ)+2)*‖diagHam lam‖^n) := by
  have he := remainder hg hψ ht n
  have ha : ‖(weight ψ z : ℂ) * phase (n+1) t‖ = weight ψ z := by
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg _ _)]
  rw [add_comm (weight ψ z)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he ha.le)

end Qatlib.Papers.ImagDBrak24.MainResults.FactorBound
