/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One advice family independent of the separation exponent

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics

namespace Spike
variable {n : ℕ}

/-- Put mass 1/√n on a uniform draw, with the rest on the first rank.
The definition at length zero is unused. -/
def prior (n : ℕ) (x : Fin n) :=
  (1 / Real.sqrt n) / (n:ℝ) + if x.val = 0 then 1 - 1 / Real.sqrt n else 0

theorem unit (hn : 1 ≤ n) : 1 / Real.sqrt n ≤ 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn'
  exact div_le_self zero_le_one hs

theorem pos (hn : 1 ≤ n) (x : Fin n) : 0 < prior n x := by
  have hn' : 0 < n := hn
  unfold prior
  refine add_pos_of_pos_of_nonneg (by positivity) ?_
  split
  · exact sub_nonneg.mpr (unit hn)
  · exact le_rfl

theorem decreasing (hn : 1 ≤ n) : Antitone (prior n) := by
  intro i j hij
  unfold prior
  apply add_le_add_right
  have he : i.val ≤ j.val := hij
  split_ifs with h h'
  · exact le_rfl
  · omega
  · exact sub_nonneg.mpr (unit hn)
  · exact le_rfl

theorem split_mean (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ i, prior n i * f i =
    (1 / Real.sqrt n) / (n:ℝ) * ∑ i, f i +
      (1 - 1 / Real.sqrt n) * f ⟨0,hn⟩ := by
  simp only [prior,add_mul,sum_add_distrib,← mul_sum]
  congr 1
  rw [sum_eq_single_of_mem (⟨0,hn⟩ : Fin n) (mem_univ _)]
  · simp
  · intro i _ hi
    have h : i.val ≠ 0 := fun e => hi (Fin.ext e)
    simp [h]

theorem law (hn : 1 ≤ n) : IsProbDist n (prior n) := by
  refine ⟨fun i => (pos hn i).le,?_⟩
  have h := split_mean hn (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [h,div_mul_cancel₀ _ hn']
  ring

theorem sum_rank (n : ℕ) :
    ∑ i : Fin n, (i.val + 1 : ℝ) = (n:ℝ) * ((n:ℝ)+1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i+1:ℝ))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

end Spike

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
