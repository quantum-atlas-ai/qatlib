/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.RoundedCaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Worst-case integer budgets and the strict factor-three bound

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Real Qatlib.Papers.QuantumSearch05.MainResults
variable {q m n : ℕ} {ε d x : ℝ}

namespace Budget

/-- Pairing two classical tests per new quantum query bounds the caps both ways. -/
theorem compared (x : ℝ) :
    anyDepth x ≤ classical x ∧ classical x ≤ 2*anyDepth x := by
  have hc := (least_classical x _).mp le_rfl
  have ha := (least x _).mp le_rfl
  rw [least,least_classical]
  push_cast at hc ha ⊢
  exact ⟨by linarith,ha⟩

/-- The least odd exponent cannot be more costly than any recursive choice. -/
theorem saves (hx : 0 < x) : anyDepth x ≤ phase x := by
  rw [least,phase,← three_pow_eq_two_mul_queries]
  exact (least_depth hx _).mp le_rfl

/-- The case 1<x≤2 is an equality exception to strict classical disadvantage. -/
theorem tied (hx : 1 < x) (hu : x ≤ 2) : anyDepth x = 1 ∧ classical x = 1 := by
  have hc : classical x ≤ 1 := (least_classical _ _).mpr (by norm_num; assumption)
  have ha : ¬ anyDepth x ≤ 0 := by rw [least]; norm_num; exact hx
  obtain ⟨hh,_⟩ := compared x
  omega

/-- The previous available odd exponent falls strictly short of x. -/
theorem previous (hx : 0 < x) (hm : depth x = m+1) :
    ((3^m:ℕ):ℝ) < x := by
  rw [← not_le,← least_depth hx,hm]
  omega

/-- For nontrivial input the recursive budget is bounded by three times
the new one minus two. Equality of the unrounded ratio with three never occurs. -/
theorem bounded (hx : 1 < x) :
    phase x + 2 ≤ 3*anyDepth x ∧ 2*phase x < 3*classical x := by
  have hp := zero_lt_one.trans hx
  cases hm : depth x with
  | zero =>
    have h := (least_depth hp 0).mp hm.le
    norm_num at h
    linarith
  | succ m =>
    have h := previous hp hm
    rw [three_pow_eq_two_mul_queries] at h
    have h₁ : ¬ anyDepth x ≤ queries m := (least x _).not.mpr h.not_ge
    have h₂ : ¬ classical x ≤ 2*queries m := (least_classical x _).not.mpr h.not_ge
    rw [phase,hm,queries_succ]
    omega

/-- The three ratios refer to positive integer budgets. -/
theorem ratios (hx : 1 < x) :
    1 ≤ (phase x:ℝ)/anyDepth x ∧ (phase x:ℝ)/anyDepth x < 3 ∧
      2/3 < (classical x:ℝ)/phase x := by
  have h₀ : 0 < anyDepth x := lt_of_not_ge (by rw [least]; norm_num; exact hx)
  have h := saves (zero_lt_one.trans hx)
  have h₁ := h₀.trans_le h
  have hp : 0 < (anyDepth x:ℝ) := by exact_mod_cast h₀
  have hh : 0 < (phase x:ℝ) := by exact_mod_cast h₁
  rw [le_div_iff₀ hp,div_lt_iff₀ hp,lt_div_iff₀ hh,one_mul]
  obtain ⟨ha,hb⟩ := bounded hx
  have ht : (2:ℝ)*phase x < 3*classical x := by exact_mod_cast hb
  exact ⟨by exact_mod_cast h,by exact_mod_cast (by omega : phase x < 3*anyDepth x),
    by linarith⟩

end Budget

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
