/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieSchedule
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Contraction under a fresh random proposal

The conditional error is summed over all sites. Its expected
one-step decrease depends only on this sum, even when the individual
conditional probabilities differ.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Finset
variable {n t : ℕ} {r : ℝ} {p : Fin n → ℝ}

/-- Total marginal error at rate r for the conditional comparison law. -/
def error (r : ℝ) (p : Fin n → ℝ) := ∑ i, |p i-target r|

/-- The equilibrium expectation is controlled by the marginal error. -/
theorem against_product {f : Bits n → ℝ} (hf : Payoff f) {b : Bath}
    (hp : Balanced b.rate p) :
    |avg (ones p) f-avg (ones (fun _ => target b.rate)) f| ≤ 2*error b.rate p := by
  have hn := b.rate_bounds.1
  apply (product_error hf (hp.physical hn) ((target_balanced b).physical hn)).trans_eq
  unfold error
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [ones,abs_sub_comm]

private theorem centered (b : Bath) (x : ℝ) :
    |b.rate*(1-x)-target b.rate| = b.rate*|x-target b.rate| := by
  have hp : 0 < 1+b.rate := by linarith [b.rate_bounds.1]
  have he : b.rate*(1-x)-target b.rate = -b.rate*(x-target b.rate) := by
    unfold target; field_simp; ring
  rw [he,abs_mul,abs_neg,abs_of_nonneg b.rate_bounds.1]

private theorem one_site (b : Bath) (p : Fin n → ℝ) (i : Fin n) :
    error b.rate (update ⟨i,b⟩ p) =
      error b.rate p - (1-b.rate)*|p i-target b.rate| := by
  unfold error
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => |p j-target b.rate|) (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, |update ⟨i,b⟩ p j-target b.rate|) =
      ∑ j ∈ univ.erase i, |p j-target b.rate| := by
    refine sum_congr rfl fun j hj => ?_
    simp [update,(mem_erase.mp hj).1]
  rw [he]
  simp only [update,Function.update_self,centered]
  ring

/-- Contraction factor for the expected marginal error after a fresh
uniform site choice. -/
def factor (n : ℕ) (r : ℝ) := 1-(1-r)/n

/-- The factor is a number between zero and one. -/
theorem factor_bounds (hn : 0 < n) (b : Bath) :
    factor n b.rate ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (by linarith [b.rate_bounds.1])),
    sub_le_self _ (div_nonneg (sub_nonneg.mpr b.rate_bounds.2) hp.le)⟩

/-- Averaging the exact one-site contraction over all choices. -/
theorem contraction (hn : 0 < n) (b : Bath) (p : Fin n → ℝ) :
    (∑ i : Fin n, error b.rate (update ⟨i,b⟩ p))/n =
      factor n b.rate*error b.rate p := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [one_site,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,factor]
  unfold error
  field_simp

/-- The summed error from changing the target in a single cooling
step is at most the number of coordinates times the step size. -/
theorem motion (hn : 0 < n) (ht : t+1 ≤ n^5) (p : Fin n → ℝ) :
    error (bath n (t+1)).rate p ≤ error (bath n t).rate p + 1/(n:ℝ)^4 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : (bath n (t+1)).rate ≤ (bath n t).rate := by
    rw [← sub_nonneg,difference hn ht]
    positivity
  have he := target_change (bath n (t+1)).rate_bounds.1 hu
  rw [difference hn ht] at he
  have h (i : Fin n) :
      |p i-target (bath n (t+1)).rate| ≤ |p i-target (bath n t).rate| + 1/(n:ℝ)^5 :=
    (abs_sub_le _ _ _).trans (add_le_add le_rfl he)
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact congrArg (_+·) (show (n:ℝ)*(1/(n:ℝ)^5) = 1/(n:ℝ)^4 by field_simp)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
