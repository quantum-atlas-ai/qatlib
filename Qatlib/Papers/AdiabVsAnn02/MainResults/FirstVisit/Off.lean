/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The off branch after the initial high temperatures

Leaf flips preserve counting measure. Every proposed root change incurs
at most one cap charge after subtracting the uniform allowance. No ordering
or lower bound on these bath rates is needed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- While the root is off, updating a leaf transports the previous
excess by a permutation. -/
theorem off_leaf (l : List (Trial n)) (b : Bath) (i : Fin n) (z : Bits n) :
    excess (⟨some i,b⟩::l) (false,z) ≤ excess l (false,flip i z) := by
  simp only [excess,leaf_off,List.length_cons,Nat.cast_add,Nat.cast_one]
  exact max_le_max le_rfl (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (allowance_nonneg _)) _)

/-- A root proposal can only add a single cap charge. -/
theorem off_root (l : List (Trial n)) {b : Bath} (hb : b.rate ≤ 63/64) (z : Bits n) :
    excess (⟨none,b⟩::l) (false,z) ≤ charge z + excess l (false,z) := by
  have hc := charge_nonneg z
  have he := excess_nonneg l (false,z)
  have ha := allowance_nonneg n
  refine max_le (add_nonneg hc he) ?_
  rw [List.length_cons,Nat.cast_add,Nat.cast_one]
  rcases le_or_gt (80 * (n-hammingWeight z)) n with h|h
  · refine (sub_le_self _ (by positivity)).trans ?_
    exact (success_bounds _ _ _).2.trans (le_add_of_le_of_nonneg (charge_covers h) he)
  let a := b.accept (energy (true,z) - energy (false,z))
  have h₀ : 0 ≤ a := (b.bounds _).1
  have h₁ : a * success l true z ≤ allowance n :=
    (mul_le_of_le_one_right h₀ (success_bounds _ _ _).2).trans (off_accept hb z h)
  have h₂ := mul_le_of_le_one_left (success_bounds l false z).1 (sub_le_self (1:ℝ) h₀)
  have h₃ : success l false z ≤ excess l (false,z) + l.length * allowance n :=
    restore l (false,z)
  rw [success,hit,ite_eq_right (show ¬goal (false,z) by simp [goal])]
  change a * success l true z + (1-a) * success l false z - _ ≤ _
  linarith

/-- Counting measure bounds the part of off-branch visits exceeding
the common reserve. The bound allows any prescribed root frequency. -/
theorem off_sum (l : List (Trial n)) (hl : ∀ c ∈ l, c.bath.rate ≤ 63/64) :
    (∑ z : Bits n, excess l (false,z)) ≤ l.length * (357/320:ℝ)^n := by
  induction l with
  | nil => simp [excess_nil,reward,goal]
  | cons c l ih =>
    have hc := hl _ (List.mem_cons_self ..)
    have ht := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    rcases c with ⟨i,b⟩
    cases i with
    | none =>
      refine (sum_le_sum fun z _ => off_root l hc z).trans ?_
      rw [sum_add_distrib,charge_sum]
      exact add_le_add le_rfl ht
    | some i =>
      refine (sum_le_sum fun z _ => off_leaf l b i z).trans ?_
      have he : (∑ z, excess l (false,flip i z)) = ∑ z, excess l (false,z) :=
        Fintype.sum_equiv (flipPerm i) _ _ (fun _ => rfl)
      rw [he]
      exact le_add_of_nonneg_of_le (by positivity) ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
