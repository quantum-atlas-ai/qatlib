/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.TwoRows
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.DeletedSlot
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.TerminalGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single good event for the whole terminal interval

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace EndBand

variable {x y z : Bits n} {q r d μ : ℝ}


/-- A strictly positive extension of the trial to the removed coordinate.
Only inequalities on the other coordinates are required. -/
def comparison (π : Equiv.Perm (Bits n)) (q s : ℝ) :=
  test (cheap n q) π (factor q s*n) 1

/-- The variational estimate at all retained rows, with the actual matrix of (3). -/
theorem rows (hn : 25 ≤ n) (h : Cut q) (he : ¬defective q π)
    (hs : 9/10 ≤ s) (ht : s < 1) (hx : x ≠ π (origin n)) :
    ((1-s)/2*n+margin q s)*comparison π q s x ≤
      (model π s *ᵥ comparison π q s) x := by
  rw [model,field_action]
  have hu : (25:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hl : cost π x ≤ n*q
  · have hi := (cheap_cost π x q).mpr hl
    have hv : comparison π q s x = factor q s*n := by simp [comparison,test,hi]
    have hw : cost π x ≤ n*q+1 := by linarith
    rw [hv,comparison,clean_sum he hw]
    exact low_row h hs ht (cost_ge hx) (Nat.cast_nonneg n)
  have hi := mt (cheap_cost π x q).mp hl
  have hv : comparison π q s x = 1 := by simp [comparison,test,hi]
  rw [hv,mul_one,mul_one]
  by_cases hw : cost π x ≤ n*q+1
  · rw [comparison,clean_sum he hw]
    exact middle_row h hs ht (le_of_not_ge hl) hu
  have hp : 0 ≤ factor q s := by linarith [factor_bound h hs ht]
  exact outer_row h hs ht (le_of_not_ge hw)
    (far_sum he x (mul_nonneg hp (Nat.cast_nonneg n)))

/-- The rational expression on page 16 bounds the actual spectral gap
below throughout [0.9,1], including the endpoint by the terminal spectrum. -/
theorem page_sixteen (hn : 25 ≤ n) (h : Cut q) (he : ¬defective q π)
    (hs : s ∈ Icc (9/10:ℝ) 1) :
    67/80 ≤ margin q s ∧ margin q s ≤ gap π s := by
  have : NeZero n := ⟨by omega⟩
  rcases hs.2.eq_or_lt with rfl|ht
  · rw [margin_end h,terminal_gap]
    norm_num
  have hp : 0 < factor q s := by linarith [factor_bound h hs.1 ht]
  have hh : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hz : ∀ z, 0 < comparison π q s z :=
    test_pos _ _ (mul_pos hp hh) one_pos
  have hu : (1-s)/2*n+margin q s ≤ upper (cost π) s :=
    second_test (field_hermitian (cost π) s) (field_sign _ ht.le)
      hz (π (origin n)) (fun _ hx => rows hn h he hs.1 ht hx)
  refine ⟨(margin_bounds h hs.1 ht).1,?_⟩
  rw [gap]
  linarith [trial_minimum π s]

end EndBand

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
