/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.QueryAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A classical sampling program with replacement, including its final guess

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

/-- Take up to q membership tests on successive entries of the sample.
The last independent item is returned untested if all tests fail. -/
def run (M : I → Bool) : (q : ℕ) → (Fin (q+1) → I) → I × ℕ
  | 0, s => (s 0,0)
  | q+1, s =>
    if M (s 0) then (s 0,1)
    else let y := run M q (Fin.tail s)
         (y.1,y.2+1)

/-- The actual number of tests is bounded on each individual list. -/
theorem limited (M : I → Bool) (q : ℕ) (s : Fin (q+1) → I) : (run M q s).2 ≤ q := by
  induction q with
  | zero => exact le_rfl
  | succ q ih =>
    rw [run]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih _)

/-- Failure means every sample is unmarked, including the untested one. -/
theorem unsuccessful (M : I → Bool) (q : ℕ) (s : Fin (q+1) → I) :
    M (run M q s).1 = false ↔ ∀ j, M (s j) = false := by
  induction q with
  | zero => simp [run,Fin.forall_fin_succ]
  | succ q ih =>
    rw [run,Fin.forall_fin_succ]
    cases h : M (s 0)
    · simpa [Fin.tail] using ih (Fin.tail s)
    · simp [h]

variable [Fintype I] {ψ : QState I}

/-- Expectation over independent draws with the original data distribution. -/
def average (ψ : QState I) (q : ℕ) (g : (Fin q → I) → ℝ) :=
  ∑ s : Fin q → I, (∏ j, BornProb ψ (s j)) * g s

/-- Constants have the correct expectation on every sample size. -/
theorem constant (h : Normalized ψ) (q : ℕ) (a : ℝ) :
    average ψ q (fun _ => a) = a := by
  have eq := Fintype.prod_sum (κ := fun _ : Fin q => I) (fun _ x => BornProb ψ x)
  simp only [bornProb_sum_eq_one h,Finset.prod_const_one] at eq
  rw [average,← Finset.sum_mul,← eq,one_mul]

/-- Split the first draw from the remaining independent sample. -/
theorem split_draw (ψ : QState I) (g : (Fin (q+1) → I) → ℝ) :
    average ψ (q+1) g =
      ∑ x, BornProb ψ x * average ψ q (fun s => g (Fin.cons x s)) := by
  let e := Fin.consEquiv (n:=q) (fun _ => I)
  let w (a : I × (Fin q → I)) :=
    BornProb ψ a.1 * ((∏ j, BornProb ψ (a.2 j)) * g (Fin.cons a.1 a.2))
  have h : (∑ a, w a) = average ψ (q+1) g := by
    refine Fintype.sum_equiv e _ _ ?_
    rintro ⟨x,s⟩
    change BornProb ψ x * ((∏ j, BornProb ψ (s j)) * g (Fin.cons x s)) =
      (∏ j, BornProb ψ (Fin.cons (α:=fun _ => I) x s j)) * g (Fin.cons x s)
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]
  rw [← h,Fintype.sum_prod_type]
  simp only [w,average,Finset.mul_sum]

/-- One fixed unit of cost plus the cost of the remaining independent draws. -/
theorem add_charge (h : Normalized ψ) (g : (Fin q → I) → ℝ) :
    average ψ q (fun s => g s + 1) = average ψ q g + 1 := by
  conv_rhs => rhs; rw [← constant h q 1]
  simp only [average,mul_add,Finset.sum_add_distrib]

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
