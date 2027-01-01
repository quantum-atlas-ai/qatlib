/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Scale
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The small root of the bridge spectral equation

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- The antisymmetric eigenvalue equation. The two weights are a at
each ordinary vertex and b at an endpoint of the bridge. -/
def secular (m : ℕ) (a b x : ℝ) := ((m:ℝ)+1-b*x)*(1-a*x) - ((m:ℝ)-1)

/-- A positive low-energy root always exists for m ≥ 2. -/
theorem low_root (hm : 2 ≤ m) (ha : 0 < a) (b : ℝ) :
    ∃ x, 0 < x ∧ a*x < 1 ∧ secular m a b x = 0 := by
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h0 : 0 < secular m a b 0 := by unfold secular; linarith
  have h1 : secular m a b a⁻¹ < 0 := by
    unfold secular
    rw [mul_inv_cancel₀ ha.ne',sub_self,mul_zero]
    linarith
  have hc : Continuous (secular m a b) := by unfold secular; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (inv_pos.mpr ha).le hc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨h1.le,h0.le⟩)
  refine ⟨x,hx.1.lt_of_ne (by rintro rfl; exact h0.ne he.symm),?_,he⟩
  have ht := hx.2.lt_of_ne (by rintro rfl; exact h1.ne he)
  exact (mul_lt_mul_of_pos_left ht ha).trans_eq (mul_inv_cancel₀ ha.ne')

/-- Every lower candidate has a strictly positive antisymmetric polynomial. -/
theorem before_root (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b) (hu : b ≤ 2*a)
    (hx : a*x < 1) (he : secular m a b x = 0) (hy : y < x) :
    0 < secular m a b y := by
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hy' := (mul_lt_mul_of_pos_left hy ha).trans hx
  have hp : 0 < a*((m:ℝ)+1) + b - b*(a*x+a*y) := by
    nlinarith [mul_lt_mul_of_pos_left hx hb,mul_lt_mul_of_pos_left hy' hb]
  have hq := mul_pos (sub_pos.mpr hy) hp
  unfold secular at *
  linarith

/-- At low energy the clique-symmetric equation cannot hold for any
nonzero eigenvalue. -/
theorem even_ne (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hy : a*y < 1) (hne : y ≠ 0) :
    ((m:ℝ)-1-b*y)*(1-a*y)-((m:ℝ)-1) ≠ 0 := by
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < a*((m:ℝ)-1) + b*(1-a*y) := by
    exact add_pos (mul_pos ha (by linarith)) (mul_pos hb (sub_pos.mpr hy))
  convert mul_ne_zero (neg_ne_zero.mpr hne) hp.ne' using 1
  ring

/-- The root is controlled by 2/(ma) with explicit size-independent
additive shifts of m in both denominators. -/
theorem root_bounds (ha : 0 < a) (hb : 0 < b) (hu : b ≤ 2*a)
    (hp : 0 < x) (hx : a*x < 1) (he : secular m a b x = 0) :
    2/(((m:ℝ)+3)*a) ≤ x ∧ x ≤ 2/(((m:ℝ)+1)*a) := by
  unfold secular at he
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  have ht := mul_lt_mul_of_pos_left hx hb
  have h1 := mul_pos hb (mul_pos (mul_pos ha hp) hp)
  constructor
  · linarith [mul_le_mul_of_nonneg_right hu hp.le]
  · linarith [mul_lt_mul_of_pos_right ht hp]

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
