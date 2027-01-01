/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Signs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Total path weight and cancellation on the complement of B₀

Summing a binary path from one end multiplies the running expression
by a column sum of the mixer. The opposite phase from the other half
cancels it. Pairing the nonsymmetric paths proves the second identity
of Lemma 3 and also works with additional invariant weights.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


private def phase (θ : ℝ) := (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)

private theorem column (θ : ℝ) (y : Bool) : ∑ x, q θ x y = phase θ := by
  cases y <;> simp [q,phase,add_comm]

private theorem phases (θ : ℝ) : phase θ * phase (-θ) = 1 := by
  have h : (Real.cos θ : ℂ)^2 + (Real.sin θ : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  simp only [phase,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,mul_neg,← sub_eq_add_neg]
  rw [← sq_sub_sq, mul_pow,Complex.I_sq,neg_one_mul,sub_neg_eq_add,h]

private def path {n : ℕ} (α : Fin n → ℝ) (a : Fin (n+1) → Bool) :=
  ∏ i, q (α i) (a i.castSucc) (a i.succ)

private theorem sum_path {n : ℕ} (α : Fin n → ℝ) :
    ∑ a, path α a = 2 * ∏ i, phase (α i) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    let e := Fin.consEquiv (n := n+1) (fun _ => Bool)
    let tail := fun i : Fin n => α i.succ
    have hp (b : Bool) (a : Fin (n+1) → Bool) :
        path α (e (b,a)) = q (α 0) b (a 0) * path tail a := by
      rw [path,Fin.prod_univ_succ]
      change q (α 0) b (a 0) * _ = _
      congr 1
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hp,← Finset.sum_mul,column,← Finset.mul_sum,ih]
    rw [Fin.prod_univ_succ,mul_left_comm]

/-- Sum over every path, including the two possible central spins. -/
theorem total (β : Fin p → ℝ) : ∑ a, f β a = 1 := by
  have h : ∏ i, phase (edgeAngle β i) = 1 := by
    rw [prod_edges]
    apply Finset.prod_eq_one
    intro i _
    rw [(edge_angles β i).1,(edge_angles β i).2,phases]
  change ∑ a, (1/2:ℂ) * path (edgeAngle β) a = _
  rw [← Finset.mul_sum,sum_path,h]
  norm_num

/-- The contribution of the strict upper tail vanishes when the
second factor is invariant there. -/
theorem truncate (β : Fin p → ℝ) (w : Bits p → ℂ) (t : ℕ)
    (hi : ∀ a, t < T a → w (prime a) = w a) :
    ∑ a, f β a * w a = ∑ a with T a ≤ t, f β a * w a := by
  let g (a : Bits p) := f β a * w a
  have h : ∑ a with ¬ T a ≤ t, g a = 0 := by
    refine Finset.sum_involution (fun a _ => prime a) ?_ ?_ ?_ ?_
    · intro a ha
      have ht := lt_of_not_ge (Finset.mem_filter.mp ha).2
      have hh : ¬ InB0 a := fun hx => (Nat.ne_of_gt ((Nat.zero_le t).trans_lt ht))
        ((symmetric_iff a).mpr hx)
      simp only [g,prime_weight β hh,hi a ht,neg_mul,add_neg_cancel]
    · intro a ha _
      have ht := lt_of_not_ge (Finset.mem_filter.mp ha).2
      have hp := (Nat.zero_le t).trans_lt ht
      have hb := depth_bound a
      let r : Fin p := ⟨0,by omega⟩
      intro he
      have hf := congrFun he (left r)
      rw [prime_left,ite_eq_left (show r.val < T a from hp)] at hf
      exact Bool.not_ne_self _ hf
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [prime_level];exact (Finset.mem_filter.mp ha).2⟩
    · exact fun a _ => prime_twice a
  have he := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Bits p))
    (fun a => T a ≤ t) g
  rw [h,add_zero] at he
  exact he.symm

/-- Lemma 3, the sum on the symmetric strings alone. -/
theorem symmetric_total (β : Fin p → ℝ) : ∑ a with InB0 a, f β a = 1 := by
  have h := truncate β (fun _ => 1) 0 (fun _ _ => rfl)
  simpa only [mul_one,Nat.le_zero,symmetric_iff,total] using h.symm

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
