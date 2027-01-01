/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SplitRoots
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual eigenvectors at the printed truncated rates

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- Nonzero vector and the full eigenvector equation. -/
def Mode {ι : Type} [Fintype ι] (H : Matrix ι ι ℝ) (y : ι → ℝ) (v : ℝ) : Prop :=
  y ≠ 0 ∧ H *ᵥ y = v • y

/-- The background star and its printed negative branch. -/
def StarMode {ι : Type} [Fintype ι] (d x : ℝ) (r : ι → ℝ) : Prop :=
  Mode (star (rate d x) r) (spokes r (backgroundRoot d x)) (backgroundRoot d x)

/-- A.3 and A.5. The same marked block occurs once in A.3 and twice,
in the orders a,b,i and d,h,c, in A.5. Both background stars are covered. -/
theorem third_fifth (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, let x : ℝ := 1/m; StarMode 3 x (arms3 x) ∧ StarMode 3 x (arms5 x) ∧
      ∃ v, Resolved 3 x a v ∧
        Mode (triple (rate 3 x) (link 3 x)) (ray3 (link 3 x) v) v := by
  filter_upwards [resolved (by norm_num : (0:ℝ) < 3) ha,eventually_gt_atTop 0] with m h hm
  obtain ⟨v,hv⟩ := h
  have hx : 0 < (1:ℝ)/m := by positivity
  refine ⟨background_mode _ (by norm_num) hx ?_,background_mode _ (by norm_num) hx ?_,
    v,hv,triple_mode hv.low hv.equation⟩
  · simp [arms3,Fin.sum_univ_succ,link,mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  · simp [arms5,Fin.sum_univ_succ,link,mul_pow]
    ring

/-- A.4. The two background arms and the four-coordinate marked vector. -/
theorem fourth (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, let x : ℝ := 1/m; StarMode 4 x (arms4 x) ∧
      ∃ v, Resolved 4 x a v ∧
        Mode (four (rate 4 x) (link 4 x)) (ray4 (link 4 x) v) v := by
  filter_upwards [resolved (by norm_num : (0:ℝ) < 4) ha,eventually_gt_atTop 0] with m h hm
  obtain ⟨v,hv⟩ := h
  have hx : 0 < (1:ℝ)/m := by positivity
  refine ⟨background_mode _ (by norm_num) hx ?_,v,hv,four_mode hv.low hv.equation⟩
  simp [arms4,Fin.sum_univ_succ,link,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- Numerical coefficients in the two printed third-order expansions and
the respective first unequal terms. -/
theorem values (x : ℝ) :
    rate 3 x*x = 2*x-6*x^2+36*x^3 ∧ rate 4 x*x = 2*x-8*x^2+64*x^3 ∧
    third 3 x = -2-270*x^3 ∧ third 4 x = -2-640*x^3 ∧
    fourthU 3 = 1458 ∧ fourthV 3 = 1998 ∧ fourthU 4 = 4608 ∧ fourthV 4 = 5888 := by
  norm_num [third,rate,fourthU,fourthV]
  all_goals repeat' first | constructor | ring

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
