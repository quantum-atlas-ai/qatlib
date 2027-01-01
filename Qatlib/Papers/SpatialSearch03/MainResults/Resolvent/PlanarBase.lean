/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.HalfHarmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Second-order control of the main planar row sum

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

open Real

/-- Reflecting the nonzero indices interchanges the two endpoint poles. -/
theorem reflect_positive (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Ico 1 n, f (n-k) = ∑ k ∈ Ico 1 n, f k := by
  rw [sum_Ico_reflect f 1 (show n ≤ n+1 by omega)]
  simp

theorem reciprocal_endpoints (n : ℕ) [NeZero n] :
    ∑ k ∈ Ico 1 n, (((k:ℝ)/n)⁻¹ + (1 - (k:ℝ)/n)⁻¹) =
      2*n * ∑ k ∈ Ico 1 n, (k:ℝ)⁻¹ := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h : ∑ k ∈ Ico 1 n, (1 - (k:ℝ)/n)⁻¹ = ∑ k ∈ Ico 1 n, ((k:ℝ)/n)⁻¹ := by
    rw [← reflect_positive n (fun k => ((k:ℝ)/n)⁻¹)]
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.cast_sub (mem_Ico.mp hk).2.le,one_sub_div hn]
  rw [sum_add_distrib,h]
  simp_rw [inv_div,div_eq_mul_inv,← mul_sum]
  ring

def planarBase (n : ℕ) :=
  (∑ k ∈ Ico 1 n, sliceWeight ((k:ℝ)/n)) / n

def planarBaseConstant := sliceIntegral + 2*planarRate*eulerMascheroniConstant

theorem planarBase_split (n : ℕ) [NeZero n] :
    planarBase n - planarRate * planarLog n - planarBaseConstant =
      (((∑ k ∈ Ico 1 n, sliceRegular ((k:ℝ)/n)) - planarRate) / n - sliceIntegral) +
      2*planarRate * (correctedHarmonic n - eulerMascheroniConstant) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h : ∑ k ∈ Ico 1 n, sliceRegular ((k:ℝ)/n) =
      ∑ k ∈ Ico 1 n, (sliceWeight ((k:ℝ)/n) -
        planarRate * (((k:ℝ)/n)⁻¹ + (1-(k:ℝ)/n)⁻¹)) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h' : (k:ℝ) / n < 1 := (div_lt_one hn).mpr (by exact_mod_cast hu)
    exact ite_eq_right (not_or.mpr ⟨(div_pos hp hn).ne',h'.ne⟩)
  rw [h,sum_sub_distrib,← mul_sum,reciprocal_endpoints,planarLog,Real.log_pow,
    Nat.cast_ofNat,planarBase,planarBaseConstant,correctedHarmonic]
  field_simp
  ring

theorem planarBase_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ [NeZero n],
      |planarBase n - planarRate * planarLog n - planarBaseConstant| ≤ C / (n:ℝ)^2 := by
  obtain ⟨C,hc,h⟩ := regular_quadrature
  have hp := planarRate_pos
  refine ⟨C + 2*planarRate,by positivity,?_⟩
  intro n inst
  rw [planarBase_split,add_div]
  refine (abs_add_le _ _).trans (add_le_add (h n (NeZero.pos n)) ?_)
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*planarRate),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (correctedHarmonic_error (NeZero.pos n)) (by positivity)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
