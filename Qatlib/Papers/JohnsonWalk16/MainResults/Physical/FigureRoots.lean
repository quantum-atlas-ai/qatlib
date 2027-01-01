/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite-size spectral gap in Figs. 4 and 5

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

/-- Rational intervals of width one billionth at the figure's rate.
No floating point computation enters the certificate. -/
theorem figure_roots :
    ∃ a b, pair 100 (691/200000) a b ∧
      -1007861750/10^9 < a ∧ a < -1007861749/10^9 ∧
      -1002909667/10^9 < b ∧ b < -1002909666/10^9 := by
  obtain ⟨a,ha,ha'⟩ := between (n := 100) (γ := 691/200000)
    (by norm_num : (-1007861750/10^9 : ℝ) < -1007861749/10^9)
    (Or.inr (by norm_num [char,continuant]))
  obtain ⟨b,hb,hb'⟩ := between (n := 100) (γ := 691/200000)
    (by norm_num : (-1002909667/10^9 : ℝ) < -1002909666/10^9)
    (Or.inl (by norm_num [char,continuant]))
  exact ⟨a,b,pair_of_signs (ha.2.trans ((by norm_num :
    (-1007861749/10^9 : ℝ) < -1002909667/10^9).trans hb.1))
    (hb.2.trans (by norm_num)) ha' hb' (by norm_num [char,continuant]),
    ha.1,ha.2,hb.1,hb.2⟩

/-- Equation (6) at the plotted rate has a smaller low-energy gap
than the finite value two over the square root of the vertex count. -/
theorem figure_gap :
    ∃ a b, pair 100 (691/200000) a b ∧
      4952082/10^9 < b-a ∧ b-a < 4952084/10^9 ∧ b-a < 2/Real.sqrt 161700 := by
  obtain ⟨a,b,h,ha,ha',hb,hb'⟩ := figure_roots
  have he : b-a < 4952084/10^9 := by linarith
  refine ⟨a,b,h,by linarith,he,he.trans ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  have hs : Real.sqrt 161700 < 403 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
