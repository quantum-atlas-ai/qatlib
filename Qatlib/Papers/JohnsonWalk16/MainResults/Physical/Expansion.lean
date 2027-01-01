/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Entries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform error control for the two terms in the changed basis

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

open BasisChange

/-- Figure 7a after removing the mark and the overall factor. -/
def retained (n : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,small n,0,outer n;
     small n,3*n-9,0,0;
     0,0,2*n-17,-cross n;
     outer n,0,-cross n,n-2]

/-- This is the approximation already used in the critical-rate calculation. -/
theorem retained_eq (n γ : ℝ) :
    HprimeLead γ n = (-γ) • retained n - FourDefs.oracle := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [retained,HprimeLead,small,outer,cross,FourDefs.oracle]
  all_goals left; ring1

/-- The diagonal-plus-large-couplings Hamiltonian agrees with the native
three-dimensional spectral block together with the isolated r coordinate. -/
theorem leading_eq (n γ : ℝ) : H0new γ n = leadingFour γ n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H0new,leadingFour]

/-- The exact and expanded matrices differ by at most 512/n in every
unscaled entry. Constants are uniform over the sixteen entries. -/
theorem raw_bound (hn : 16 ≤ n) (i j : Fin 4) :
    |full n i j - retained n i j| ≤ 512/n := by
  obtain ⟨a,b,c⟩ := radical_bounds hn
  obtain ⟨d,e,f⟩ := diagonal_bounds hn
  have hp : 0 < n := by linarith
  have ht : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  have hr : 512 / (n * Real.sqrt n) ≤ 512/n :=
    div_le_div_of_nonneg_left (by norm_num) hp (le_mul_of_one_le_right hp.le ht)
  have ha : |full n 0 1 - small n| ≤ 512/n :=
    a.trans ((div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hr)
  have hb : |full n 0 3 - outer n| ≤ 512/n :=
    b.trans ((div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hr)
  have hc := c.trans hr
  have hh : 54/n ≤ 512/n := div_le_div_of_nonneg_right (by norm_num) hp.le
  have hg : |full n 1 3 - 0| ≤ 512/n := by
    rw [sub_zero]
    exact (omitted hn).trans (div_le_div_of_nonneg_right (by norm_num) hp.le)
  have hz : |(0:ℝ)-0| ≤ 512/n := by rw [sub_self,abs_zero];positivity
  fin_cases i <;> fin_cases j <;>
    first | exact hz | exact ha | exact hb | exact hc | exact hg
          | exact d.trans hh | exact e.trans hh | exact f.trans hh

/-- Entrywise error after restoring the signs, the oracle and the rate. -/
theorem scaled_bound (hn : 16 ≤ n) (γ : ℝ) (i j : Fin 4) :
    |changed γ n i j - HprimeLead γ n i j| ≤ |γ| * (512/n) := by
  rw [changed_eq (by linarith : 6 ≤ n),retained_eq]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_sub_sub_cancel_right,
    ← mul_sub,abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_left (raw_bound hn i j) (abs_nonneg _)

/-- The exact rotated Hamiltonian at (7) has an O(1/n²) remainder. -/
theorem critical_bound (hn : 16 ≤ n) (i j : Fin 4) :
    |changed (gammaC n) n i j - HprimeLead (gammaC n) n i j| ≤ 512 / n^2 := by
  have hp : 0 < n := by linarith
  refine (scaled_bound hn _ i j).trans ?_
  rw [abs_of_pos (by unfold gammaC; positivity)]
  unfold gammaC
  field_simp
  linarith

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
