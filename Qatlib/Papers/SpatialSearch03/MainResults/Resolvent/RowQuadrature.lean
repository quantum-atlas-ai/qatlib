/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SliceRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The nonsingular trapezoidal sum and its second-order error

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real MeasureTheory
open scoped Filter

/-- Integral of the regularized row kernel. -/
def sliceIntegral := ∫ x in (0:ℝ)..1, sliceRegular x

/-- A compactly supported bound on the second derivative within the interval.
The derivative within the closed interval vanishes outside it. -/
theorem sliceRegular_second_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDerivWithin 2 sliceRegular (Set.Icc 0 1) x| ≤ C := by
  have h := sliceRegular_smooth.continuousOn_iteratedDerivWithin
    (m:=2) (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) h.abs
  refine ⟨_,abs_nonneg (iteratedDerivWithin 2 sliceRegular (Set.Icc 0 1) z),?_⟩
  intro x
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · exact hz hx
  have hu : ¬ AccPt x (𝓟 (Set.Icc (0:ℝ) 1)) := by
    intro he
    exact hx (isClosed_Icc.closure_subset_iff.mpr Set.sdiff_subset
      (accPt_principal_iff_clusterPt.mp he).mem_closure)
  rw [show (2:ℕ) = 1 + 1 from rfl,iteratedDerivWithin_succ,
    derivWithin_zero_of_not_accPt hu,abs_zero]
  exact abs_nonneg _

theorem row_trapezoid (n : ℕ) :
    trapezoidal_integral sliceRegular n 0 1 =
      ((∑ k ∈ Ico 1 n, sliceRegular ((k:ℝ)/n)) - planarRate) / n := by
  rw [trapezoidal_integral,sliceRegular_zero,sliceRegular_one,sum_Ico_eq_sum_range]
  simp only [Nat.cast_add,Nat.cast_one,sub_zero,zero_add,mul_one]
  simp_rw [add_comm (1:ℝ)]
  ring

/-- Including the endpoint correction exactly gives a uniform O(n⁻²) error. -/
theorem regular_quadrature :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      |((∑ k ∈ Ico 1 n, sliceRegular ((k:ℝ)/n)) - planarRate) / n - sliceIntegral| ≤
        C / (n:ℝ)^2 := by
  obtain ⟨C,hc,h⟩ := sliceRegular_second_bound
  refine ⟨C/12,by positivity,?_⟩
  intro n hn
  have hs : ContDiffOn ℝ 2 sliceRegular (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one];exact sliceRegular_smooth
  have he := trapezoidal_error_le_of_c2 hs
    (ζ:=C) (by rw [Set.uIcc_of_le zero_le_one];exact h) hn
  rw [trapezoidal_error,row_trapezoid,sub_zero,abs_one,one_pow,one_mul] at he
  exact he.trans_eq (by ring)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
