/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Digits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Soundness of the integer coefficient comparisons
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

namespace NumberData

variable {P Q : Digits} {A₀ B₀ E₀ : ℤ}

/-- Translation of the harmonic numerator to the finite physical slope. -/
private theorem slope_eq (hp : P.positive) :
    2*(P.width:ℝ)^2*(real P.rate-Hermite.slope (real P.width)) =
      2*(P.rate:ℝ)*(P.width:ℝ)^2/den-kineticRate*(den:ℝ)^2 := by
  have hd := den_pos
  have hw : 0 < (P.width:ℝ) := by exact_mod_cast hp.1
  unfold Hermite.slope real
  field_simp

private theorem correction_sign (hp : P.positive) :
    0 < 4*(P.width:ℝ)^4*(den:ℝ)^2 := by
  have hd := den_pos
  have hw : 0 < (P.width:ℝ) := by exact_mod_cast hp.1
  positivity

/-- Soundness of the lower coefficient test, including the possible
irrational coefficient rounding on the whole real line. -/
theorem Digits.below (h : P.lower A₀) : P.sheet.Below (real A₀) := by
  obtain ⟨hp,ht,hu,hc,hq⟩ := h
  have hd := den_pos
  have hw : 0 < (P.width:ℝ) := by exact_mod_cast hp.1
  have hs : 0 < real P.width := div_pos hw hd
  apply NumberData.below hs
  · have hh : 2*(P.rate:ℝ)*(P.width:ℝ)^2 ≤ 38413742150*(den:ℝ)^2 := by exact_mod_cast ht
    have hv := mul_le_mul_of_nonneg_right kinetic_bounds.1 (sq_nonneg (den:ℝ))
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < 2*(P.width:ℝ)^2)
    rw [slope_eq hp]
    rw [div_mul_eq_mul_div] at hv
    linarith only [hv,div_le_div_of_nonneg_right hh hd.le]
  · have hh : (P.constant 1:ℝ) ≤ 0 := by exact_mod_cast hc
    rw [P.constant_eq] at hh
    have hv := nonpos_of_mul_nonpos_right hh (by positivity : 0 < 2*(den:ℝ)^3)
    rw [unit]
    linarith only [hv]
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast hu) hd.le).trans fourth_bounds.1
  have hh : (P.correction A₀ 38413742151 1:ℝ) ≤ 0 := by exact_mod_cast hq
  rw [correction_eq hp] at hh
  have hv := nonpos_of_mul_nonpos_right hh (correction_sign hp)
  have ha : kineticRate ≤ real 38413742151 := by simpa [real] using kinetic_bounds.2
  rw [unit]
  linarith only [hv,div_le_div_of_nonneg_right ha
    (by positivity : 0 ≤ 4*real P.width^4)]

/-- Soundness of the complementary upper coefficient test. -/
theorem Digits.above (h : P.upper A₀) : P.sheet.Above (real A₀) := by
  obtain ⟨hp,ht,hu,hc,hq⟩ := h
  have hd := den_pos
  have hw : 0 < (P.width:ℝ) := by exact_mod_cast hp.1
  have hs : 0 < real P.width := div_pos hw hd
  apply NumberData.above hs
  · have hh : 38413742151*(den:ℝ)^2 ≤ 2*(P.rate:ℝ)*(P.width:ℝ)^2 := by exact_mod_cast ht
    have hv := mul_le_mul_of_nonneg_right kinetic_bounds.2 (sq_nonneg (den:ℝ))
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*(P.width:ℝ)^2)
    rw [slope_eq hp]
    rw [div_mul_eq_mul_div] at hv
    linarith only [hv,div_le_div_of_nonneg_right hh hd.le]
  · have hh : 0 ≤ (P.constant (-1):ℝ) := by exact_mod_cast hc
    rw [P.constant_eq] at hh
    have hv := nonneg_of_mul_nonneg_right hh (by positivity : 0 < 2*(den:ℝ)^3)
    rw [show real (-1) = -unit by simp [real,unit,neg_div]] at hv
    linarith only [hv]
  · exact fourth_bounds.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hu) hd.le)
  have hh : 0 ≤ (P.correction A₀ 38413742150 (-1):ℝ) := by exact_mod_cast hq
  rw [correction_eq hp,show real (-1) = -unit by simp [real,unit,neg_div]] at hh
  have hv := nonneg_of_mul_nonneg_right hh (correction_sign hp)
  have ha : real 38413742150 ≤ kineticRate := by simpa [real] using kinetic_bounds.1
  linarith only [hv,div_le_div_of_nonneg_right ha
    (by positivity : 0 ≤ 4*real P.width^4)]

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
