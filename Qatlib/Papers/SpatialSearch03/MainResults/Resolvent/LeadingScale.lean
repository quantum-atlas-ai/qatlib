/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecondError
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CenterLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Transferring the critical clock from finite sums to a leading term

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ ε J S q : ℝ}

/-- A relative error specification for a leading expression for S₂,d,
allowing both the integrable and logarithmic regimes. -/
def Leading (d : ℕ) (L : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
    0 < L n ∧ |L n - latSum2 n d| ≤ ε * latSum2 n d

/-- Above four dimensions the leading expression is precisely I₂,d,
the normalized inverse-square momentum integral. -/
theorem leading_high (d : ℕ) (hd : 5 ≤ d) :
    Leading d (fun _ => continuumSecond d) := by
  intro ε he
  have hd' : 0 < d := by omega
  have hr : 0 < (d:ℝ) := by exact_mod_cast hd'
  let z := (4 * (d:ℝ))⁻¹ * (8 * (d:ℝ))⁻¹
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (6 * budget d / (ε * z))
  refine ⟨max (2*d+1) m,?_⟩
  intro n hn inst
  have hi : 1 < n := by omega
  have hu : 1 ≤ (n:ℝ) := by exact_mod_cast hi.le
  have hl : (n:ℝ) ≤ (n:ℝ)^(d-4) := by
    simpa only [pow_one] using pow_le_pow_right₀ hu (show 1 ≤ d-4 by omega)
  refine ⟨continuum_second_pos hd,?_⟩
  rw [abs_sub_comm]
  apply le_of_mul_le_mul_left _ (volume_pos n (d-4))
  refine (second_moment_error hd (by omega)).trans ?_
  have hx := (div_le_iff₀ (mul_pos he hz)).mp (hm.le.trans
    ((Nat.cast_le.mpr (show m ≤ n by omega)).trans hl))
  exact hx.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (second_floor hi hd') he.le) (by positivity))

/-- Passing from a relative error in a moment to the error in the
ratio of its positive square roots does not amplify the bound. -/
theorem root_ratio (hs : 0 < S) (hj : 0 < J) (he : |J-S| ≤ ε*S) :
    |Real.sqrt J / Real.sqrt S - 1| ≤ ε := by
  have h := Real.sqrt_pos.mpr hs
  let q := Real.sqrt J / Real.sqrt S
  have hq : 0 < q := div_pos (Real.sqrt_pos.mpr hj) h
  have hh : |q^2 - 1| ≤ ε := by
    unfold q
    rw [div_pow,Real.sq_sqrt hj.le,Real.sq_sqrt hs.le,div_sub_one hs.ne',
      abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact he
  rw [show (1:ℝ) = 1^2 by norm_num,sq_sub_sq,abs_mul] at hh
  exact (le_mul_of_one_le_left (abs_nonneg (q-1))
    ((le_add_of_nonneg_left hq.le).trans (le_abs_self _))).trans hh

/-- Exact matching of the physical observation times in the two normalizations. -/
theorem clock_shift (hn : 1 < n) (hd : 0 < d) (J τ γ : ℝ) :
    (Real.sqrt J / Real.sqrt (latSum2 n d) * τ) * width n d / γ =
      τ * Real.sqrt ((n:ℝ)^d * J) / γ := by
  have hs := Real.sqrt_pos.mpr (latSum2_pos hn hd)
  rw [width,Real.sqrt_mul (volume_pos n d).le,Real.sqrt_mul (volume_pos n d).le]
  congr 1
  field_simp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
