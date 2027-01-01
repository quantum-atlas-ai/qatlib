/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Coexist
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Interior and slope constraints at positive temperature

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- For any positive temperature some strictly positive weight gives
strictly negative free energy. -/
theorem negative_trial (ha : 0 < a) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, freeEnergySym 3 a x < 0 := by
  let x := exp (-13/a)
  have hx : 0 < x := exp_pos _
  have hu : x < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ha)
  refine ⟨x,⟨hx,hu⟩,?_⟩
  have hs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le)
    (log_nonpos (sub_nonneg.mpr hu.le) (sub_le_self _ hx.le))
  have hg : gSym 3 x ≤ 12*x := by
    unfold gSym
    linarith only [mul_le_mul_of_nonneg_right hu.le (sq_nonneg x),sq_nonneg x]
  have hv : a*log x = -13 := by
    rw [show x = exp (-13/a) by rfl,log_exp,mul_div_cancel₀ _ ha.ne']
  rw [freeEnergySym_eq_add,entropyTerm]
  linarith only [hg,hx,mul_nonpos_of_nonneg_of_nonpos ha.le hs,congrArg (x * ·) hv]

/-- Positive temperature excludes both pure endpoint layers. -/
theorem Winner.interior (h : Winner a x) (ha : 0 < a) : x ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨y,hy,hv⟩ := negative_trial ha
  have hn : freeEnergySym 3 a x < 0 := lt_of_le_of_lt (h.2 ⟨hy.1.le,hy.2.le⟩) hv
  refine ⟨lt_of_le_of_ne h.1.1 ?_,lt_of_le_of_ne h.1.2 ?_⟩ <;>
    rintro rfl <;> norm_num [freeEnergySym,gSym] at hn

/-- A scale-free control of the singular part of the log odds. -/
theorem odds_bound (hx : 0 < x) (hu : x ≤ 0.028) :
    x*(log (1-x)-log x) ≤ 0.2 := by
  have he := log_le_sub_one_of_pos (by positivity : 0 < 1/(2^3*x))
  rw [log_div (by norm_num) (by positivity),log_one,log_mul (by norm_num) hx.ne',log_pow] at he
  push_cast at he
  have hl := log_nonpos (by linarith : 0 ≤ 1-x) (sub_le_self _ hx.le)
  have hv : x*(1/(2^3*x)) = 1/8 := by field_simp;ring
  linarith only [mul_le_mul_of_nonneg_left he hx.le,mul_le_mul_of_nonneg_left hl hx.le,
    mul_le_mul_of_nonneg_left log_two_tight.2 hx.le,hv,hx,hu]

/-- At a stationary point of the lower branch the temperature is large
relative to the weight even when both tend to zero. -/
theorem lower_scale (ha : 0 ≤ a) (hx : 0 < x) (hu : x ≤ 0.028)
    (he : slope a x = 0) : 50*x ≤ a := by
  have hc : 10 ≤ 12-40*x+28*x^2 := by linarith only [hu,sq_nonneg x]
  unfold slope at he
  linarith only [congrArg (x * ·) he,mul_le_mul_of_nonneg_left hc hx.le,
    mul_le_mul_of_nonneg_left (odds_bound hx hu) ha]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
