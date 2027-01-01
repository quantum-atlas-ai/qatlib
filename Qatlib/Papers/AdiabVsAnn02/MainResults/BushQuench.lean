/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A quench without equilibrium tracking

Section 3 allows a prescribed sequence of bit choices. Starting directly
from the uniform law, keep the root fixed and visit each leaf at a low,
strictly positive temperature. The initially on branch alone yields a
constant success probability. This does not start at the equilibrium
checkpoint considered on p. 12 of arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Bush

open Finset
open scoped Classical
variable {n : ℕ}

/-- Visit the given leaves, with no trial on the root. -/
def visit (b : Bath) (l : List (Fin n)) : List (Trial n) :=
  l.map fun i => ⟨some i,b⟩

/-- In the on branch a missing bit is repaired with certainty. The
only risk comes from changing a bit that was already correct. -/
theorem leaf_on (b : Bath) (i : Fin n) (z : Bits n) :
    b.accept (energy (true,flip i z) - energy (true,z)) =
      if z i then b.rate else 1 := by
  have h := flip_weight i z
  simp only [energy,bushCost_true]
  cases hi : z i with
  | true =>
    simp [hi,bitToNat] at h
    rw [← h,Nat.cast_add,Nat.cast_one]
    have h₁ : b.accept 1 = b.rate := by simpa using b.up 1
    rw [show (n:ℝ)-hammingWeight (flip i z) - (n-(hammingWeight (flip i z)+1):ℝ) = 1 by ring]
    exact h₁
  | false =>
    simp [hi,bitToNat] at h
    rw [h,Nat.cast_add,Nat.cast_one]
    apply b.down
    linarith

/-- For root one, a schedule covering every remaining false bit loses at
most one unit-uphill acceptance probability per proposal. -/
theorem visit_bound (b : Bath) (l : List (Fin n)) (z : Bits n) (h : ∀ i, i ∉ l → z i = true) :
    1-l.length*b.rate ≤ success (visit b l) true z := by
  induction l generalizing z with
  | nil =>
    have h₀ (i) : z i = true := h i (by simp)
    simp [success,visit,hit,goal,hammingWeight,h₀,bitToNat]
  | cons i l ih =>
    have hr := b.rate_bounds.1
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    change _ ≤ hit (step energy proposal) goal (⟨some i,b⟩ :: visit b l) (true,z)
    rw [hit]
    split
    · exact sub_le_self _ (by positivity)
    change _ ≤ b.accept (energy (true,flip i z) - energy (true,z)) *
      success (visit b l) true (flip i z) +
      (1-b.accept (energy (true,flip i z) - energy (true,z))) * success (visit b l) true z
    rw [leaf_on]
    cases hz : z i with
    | false =>
      have ha (j) (hj : j ∉ l) : flip i z j = true := by
        by_cases e : j = i
        · simp [e,flip_here,hz]
        · exact (flip_else e z).trans (h j (by simp [e,hj]))
      simp only [Bool.false_eq_true,ite_false,one_mul,sub_self,zero_mul,add_zero]
      linarith [ih (flip i z) ha]
    | true =>
      have ha (j) (hj : j ∉ l) : z j = true := by
        by_cases e : j = i
        · exact e.symm ▸ hz
        · exact h j (by simp [e,hj])
      simp only [ite_true]
      have hp := mul_nonneg hr (success_bounds (visit b l) true (flip i z)).1
      have hu := mul_le_of_le_one_right hr (success_bounds (visit b l) true z).2
      linarith [ih z ha]

/-- A complete sweep of the n leaves at a constant bath. -/
def sweep (n : ℕ) (b : Bath) : List (Trial n) := visit b univ.toList

/-- This is a valid nonincreasing temperature schedule of exactly n proposals. -/
theorem sweep_schedule (n : ℕ) (b : Bath) : (sweep n b).length = n ∧ Cooling (sweep n b) := by
  refine ⟨by simp [sweep,visit],?_⟩
  unfold sweep visit Cooling
  rw [List.pairwise_map]
  exact List.pairwise_of_forall_mem_list (fun _ _ _ _ => le_rfl)

/-- Lower bound from the initially on half of the uniform distribution. -/
theorem sweep_lower (n : ℕ) (b : Bath) :
    (1-(n:ℝ)*b.rate)/2 ≤ initial (sweep n b) := by
  have h (z : Bits n) : 1-(n:ℝ)*b.rate ≤ success (sweep n b) true z := by
    simpa [sweep] using visit_bound b univ.toList z (by simp)
  have hm := avg_mono (fair_bounds n) h
  have hp : 0 ≤ avg (fair n) (success (sweep n b) false) := sum_nonneg fun z _ =>
    mul_nonneg (law_nonneg (fair_bounds n) z) (success_bounds _ _ _).1
  simp only [avg,← sum_mul,law_total,one_mul] at hm
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_of_le hp hm) (by norm_num)

/-- At a finite inverse temperature log(2n²), one sweep succeeds with
probability at least one-half minus 1/(4n). The calculation concerns
finding the optimum without following intermediate equilibrium laws. -/
theorem quench (hn : 0 < n) :
    ∃ β : ℝ, ∃ hβ : 0 ≤ β,
      let l := sweep n (.finite β hβ)
      l.length = n ∧ Cooling l ∧ 1/2 - 1/(4*(n:ℝ)) ≤ initial l := by
  have h : 1 ≤ 2*(n:ℝ)^2 := by
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  let b := Bath.finite _ (Real.log_nonneg h)
  refine ⟨_,Real.log_nonneg h,(sweep_schedule n b).1,(sweep_schedule n b).2,?_⟩
  refine le_trans (le_of_eq ?_) (sweep_lower n b)
  rw [show b.rate = (2*(n:ℝ)^2)⁻¹ by
    simp only [b,Bath.rate,Real.exp_neg,Real.exp_log (by positivity : (0:ℝ) < 2*(n:ℝ)^2)]]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Bush
