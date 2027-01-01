/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weight-space eikonal equation at the limiting ground energy
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

/-- The leading edge coefficient after scaling by `8/n³`. -/
def bond (s u : ℝ) := 2*(1-s)*√(u*(1-u))

/-- The limiting diagonal. -/
def onsite (q : ℕ) (s u : ℝ) := 2*(1-s)+s*gSym q u

/-- The nonnegative forbidden-region phase in weight coordinates. -/
def momentum (q : ℕ) (s u : ℝ) :=
  arcosh (1+(V q s u-bottom q s)/(2*bond s u))

/-- Decomposition of the limiting row sum. -/
theorem dispersion (q : ℕ) (s u : ℝ) : onsite q s u - 2*bond s u = V q s u := by
  unfold onsite bond V K
  ring

/-- The limiting bond is positive strictly inside the interval before the terminal time. -/
theorem bond_pos (hs : s < 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) : 0 < bond s u :=
  mul_pos (mul_pos (by norm_num) (sub_pos.mpr hs))
    (sqrt_pos.2 (mul_pos hu.1 (sub_pos.mpr hu.2)))

private theorem argument (q : ℕ) (hs : s < 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    1 ≤ 1+(V q s u-bottom q s)/(2*bond s u) :=
  le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (bottom_le q s (Set.Ioo_subset_Icc_self hu)))
    (mul_pos (by norm_num) (bond_pos hs hu)).le)

/-- The phase is real and nonnegative on every interior interval. -/
theorem momentum_nonneg (q : ℕ) (hs : s < 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ momentum q s u := arcosh_nonneg (argument q hs hu)

/-- The phase is strictly positive away from the minimizers. -/
theorem momentum_pos (hs : s < 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) (h : ¬ Best q s u) :
    0 < momentum q s u := by
  have he := bottom_le q s (Set.Ioo_subset_Icc_self hu)
  have ht : bottom q s < V q s u := he.lt_of_ne fun e => h
    ⟨Set.Ioo_subset_Icc_self hu,fun v hv => e.symm.le.trans (bottom_le q s hv)⟩
  exact arcosh_pos (lt_add_of_pos_right _ (div_pos (sub_pos.mpr ht)
    (mul_pos (by norm_num) (bond_pos hs hu))))

/-- Regularity of the phase including at any interior minima. -/
theorem momentum_cont (q : ℕ) (hs : s < 1) :
    ContinuousOn (momentum q s) (Set.Ioo (0:ℝ) 1) := by
  unfold momentum
  refine continuousOn_arcosh.comp (continuousOn_const.add (ContinuousOn.div ?_ ?_ ?_))
    (fun _ hu => argument q hs hu)
  · unfold V K gSym
    fun_prop
  · unfold bond
    fun_prop
  · exact fun _ hu => (mul_pos (by norm_num) (bond_pos hs hu)).ne'

/-- The exact characteristic equation associated to a limiting row. -/
theorem eikonal (q : ℕ) (hs : s < 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    onsite q s u-bottom q s = 2*bond s u*cosh (momentum q s u) := by
  rw [momentum,cosh_arcosh (argument q hs hu),mul_add,mul_one,
    mul_div_cancel₀ _ (mul_pos (by norm_num) (bond_pos hs hu)).ne']
  linarith only [dispersion q s u]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
