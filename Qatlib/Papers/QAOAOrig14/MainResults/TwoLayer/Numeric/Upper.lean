/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Coverage
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Witness

@[expose] public section

/-!
# A rigorous four-decimal enclosure for the two-layer objective

Positivity of the two-by-two shifted correlation matrix handles the last
mixer exactly. The rational point gives a strict lower bound, while the
upper bound holds at every four-angle setting.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

private theorem half_product {a b : ℝ} (h : a^2+b^2 = 1) : |a*b| ≤ 1/2 := by
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a+b)],by nlinarith [sq_nonneg (a-b)]⟩

/-- Positive leading diagonal entry of the shifted correlation matrix. -/
theorem leading_positive {u v s q : ℝ} (hu : u^2+v^2 = 1) (hs : s^2+q^2 = 1) :
    0 < 5119+10000*zz u v s q := by
  have hq : |q| ≤ 1 := by nlinarith [sq_abs q,sq_nonneg s]
  have h : |zz u v s q| ≤ 2*(1/2)*(1/2)*1 := by
    rw [show zz u v s q = (-2)*(u*v)*(s*q)*q by unfold zz; ring,
      abs_mul,abs_mul,abs_mul (-2 : ℝ),abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have he := half_product hu
    have ht := half_product hs
    gcongr
  linarith [(abs_le.mp h).1]

/-- A positive first minor and positive determinant suffice on the entire
unit circle, including the two points with zero second coordinate. -/
theorem positive_form {a b d x y : ℝ} (ha : 0 < a) (hd : 0 < a*d-b^2)
    (hx : x^2+y^2 = 1) : 0 < a*x^2+2*b*x*y+d*y^2 := by
  by_cases hy : y = 0
  · simp only [hy,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at hx ⊢
    rwa [hx,mul_one]
  have h : 0 < (a*x+b*y)^2+(a*d-b^2)*y^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
  rw [show (a*x+b*y)^2+(a*d-b^2)*y^2 = a*(a*x^2+2*b*x*y+d*y^2) by ring] at h
  exact pos_of_mul_pos_right h ha.le

/-- Strict upper bound for all four pairs of normalized coordinates. -/
theorem score_upper {u v s q C S x y : ℝ} (hu : u^2+v^2 = 1) (hs : s^2+q^2 = 1)
    (hc : C^2+S^2 = 1) (hx : x^2+y^2 = 1) :
    score u v s q C S x y < 15119/20000 := by
  have hd := shifted_positive hu hs hc
  unfold shifted at hd
  have h := positive_form (leading_positive hu hs) hd hx
  unfold score
  linarith only [h,hx]

/-- The upper bound is global in all four real angles. -/
theorem atAngles_upper (β γ : Fin 2 → ℝ) : atAngles β γ < 15119/20000 :=
  score_upper (Real.cos_sq_add_sin_sq _) (Real.sin_sq_add_cos_sq _)
    (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _)

/-- A readout identity on the original circuit transfers the strict bound
to its attained maximum. -/
theorem upper_of_readout (h : ∀ β γ, response β γ = atAngles β γ) :
    optimum < 15119/20000 := by
  obtain ⟨⟨β,γ⟩,_,he⟩ := optimum_attained.1
  change response β γ = optimum at he
  rw [← he,h]
  exact atAngles_upper _ _

/-- The displayed four-digit value is exceeded but rounds correctly, once
the physical tree response is expressed in the contracted coordinates. -/
theorem enclosure (h : ∀ β γ, response β γ = atAngles β γ) :
    7559/10000 < optimum ∧ optimum < 15119/20000 :=
  ⟨lower_of_readout (h _ _),upper_of_readout h⟩

/-- Strict nearest-integer criterion for rounding the optimum to four decimals. -/
theorem nearest (h : ∀ β γ, response β γ = atAngles β γ) :
    |10000 * optimum - 7559| < 1/2 := by
  obtain ⟨hl,hu⟩ := enclosure h
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
