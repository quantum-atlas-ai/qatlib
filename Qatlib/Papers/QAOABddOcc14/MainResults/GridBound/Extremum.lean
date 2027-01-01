/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Linear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A coefficient bound on the discrete cosine grid of Equation (39)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Polynomial Polynomial.Chebyshev

variable {k : ℕ} {P : ℝ[X]}

/-- The constant k is sharp for odd k. Only the k+1 displayed samples
are needed and the polynomial need not be odd. -/
theorem extremum (hk : Odd k) (hP : P.natDegree ≤ k) (h₀ : P.coeff 0 = 0) :
    ∃ i ≤ k, |P.coeff 1| ≤ k * |P.eval (node k i)| := by
  by_contra! h
  have hk' : 0 < k := by obtain ⟨m,rfl⟩ := hk;omega
  have ha : 0 < |P.coeff 1| :=
    lt_of_le_of_lt (by positivity) (h 0 (Nat.zero_le _))
  let c := (T ℝ k).coeff 1 / P.coeff 1
  let Q := T ℝ k - C c * P
  have hQ : Q.natDegree ≤ k := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans hP))
    rw [natDegree_T,Int.natAbs_natCast]
  have hc : Q.coeff 0 = 0 := by
    unfold Q
    rw [coeff_sub,constant_zero hk,coeff_C_mul,h₀,mul_zero,sub_zero]
  have hd : Q.coeff 1 = 0 := by
    unfold Q c
    rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ (abs_pos.mp ha),sub_self]
  refine no_alternation hk' hQ hc hd ?_
  intro i hi
  have he : (-1:ℝ)^i * (c * P.eval (node k i)) < 1 := by
    refine (le_abs_self _).trans_lt ?_
    unfold c
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul,abs_div,linear_abs hk,
      div_mul_eq_mul_div,div_lt_one ha]
    exact h i hi
  unfold Q
  rw [eval_sub,eval_T_real_node (Finset.mem_Iic.mpr hi),eval_mul,eval_C,mul_sub,
    ← pow_add,← two_mul,(even_two_mul i).neg_one_pow]
  exact sub_pos.mpr he

/-- The normalized linear-coefficient form of Equation (39). -/
theorem equation39 (hk : Odd k) (hP : P.natDegree ≤ k)
    (h₀ : P.coeff 0 = 0) (h₁ : P.coeff 1 = 1) :
    ∃ i ≤ k, 1/(k:ℝ) ≤ |P.eval (node k i)| := by
  obtain ⟨i,hi,he⟩ := extremum hk hP h₀
  have hk' : 0 < k := by obtain ⟨m,rfl⟩ := hk;omega
  rw [h₁,abs_one,mul_comm] at he
  exact ⟨i,hi,(div_le_iff₀ (by positivity)).mpr he⟩

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
