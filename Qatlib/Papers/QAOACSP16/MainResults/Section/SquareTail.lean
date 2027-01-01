/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.StrictTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict and weak versions of the squared-polynomial tail

The Walsh degree of the square is at most twice that of the
original polynomial. The strict statement needs two distinct
square values, even when the original polynomial is nonconstant.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Entropy

open PredicateFour.CSPModel PredicateFour.Typicality TypicalQaoa.QaoaState Bonami
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {V : Type} [Fintype V] [DecidableEq V]
variable {f : (V → Bool) → ℝ} {k : ℕ}

/-- Character multiplication can create no site outside the union. -/
theorem square_degree (hf : ∀ T, k < T.card → Walsh.coeff f T = 0) (T : Finset V)
    (ht : 2*k < T.card) : Walsh.coeff (fun x => f x ^ 2) T = 0 := by
  let term (A B : Finset V) (x : V → Bool) :=
    (Walsh.coeff f A * charFun A x) * (Walsh.coeff f B * charFun B x)
  have he (x : V → Bool) : f x ^ 2 = ∑ A, ∑ B, term A B x := by
    rw [← Walsh.inversion f x,sq,Finset.sum_mul]
    simp only [Finset.mul_sum,term]
  rw [funext he,Walsh.sum Finset.univ (fun A x => ∑ B, term A B x)]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [Walsh.sum Finset.univ (term A)]
  refine Finset.sum_eq_zero fun B _ => ?_
  by_cases ha : k < A.card
  · rw [Walsh.coeff]
    simp [term,hf _ ha,uniformExpect_const]
  by_cases hb : k < B.card
  · rw [Walsh.coeff]
    simp [term,hf _ hb,uniformExpect_const]
  have hs : ¬ T ⊆ A ∪ B := by
    intro h
    exact ht.not_ge ((Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
      (by omega)))
  obtain ⟨j,hj,hu⟩ := Finset.not_subset.mp hs
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt Finset.mem_union.mpr hu)
  exact Walsh.ignored hj fun x => by simp [term,charFun_flipAt,h₁,h₂]

/-- Equation (6.2) with the needed hypothesis on the square. -/
theorem equation62 (hf : ∀ T, k < T.card → Walsh.coeff f T = 0)
    (hn : ∃ x y, f x ^ 2 ≠ f y ^ 2) :
    1/4 * Real.exp (-4*k) ≤ eventMass uniformCube (fun x =>
      Real.sqrt (moment f 2) < |f x|) := by
  have h := strict (square_degree hf) hn
  rw [Nat.cast_mul,Nat.cast_ofNat,show (-2:ℝ)*(2*k) = -4*k by ring] at h
  exact h.trans (eventMass_mono _ _ _ fun x hx => (Real.sqrt_lt (second_nonneg f)
    (abs_nonneg _)).mpr (by rw [sq_abs]; exact hx))

/-- Without the extra hypothesis the non-strict event still has at
least the claimed probability for every degree. -/
theorem weak_square (hf : ∀ T, k < T.card → Walsh.coeff f T = 0) :
    1/4 * Real.exp (-4*k) ≤ eventMass uniformCube (fun x =>
      Real.sqrt (moment f 2) ≤ |f x|) := by
  have h := weak (square_degree hf)
  rw [Nat.cast_mul,Nat.cast_ofNat,show (-2:ℝ)*(2*k) = -4*k by ring] at h
  refine h.trans (eventMass_mono _ _ _ fun x hx => ?_)
  exact (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq_eq_abs _)

end Qatlib.Papers.QAOACSP16.MainResults.Entropy
