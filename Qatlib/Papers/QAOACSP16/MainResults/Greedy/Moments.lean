/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Fresh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourth moments of independent clause responses

The second moment of a sum of centered independent terms is
additive. Boundedness gives a quartic bound with no geometric
assumptions on their variable scopes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

private theorem quartic (x y : ℝ) (h : |y| ≤ 1) :
    (x+y)^4 ≤ x^4 + 4 * (x^3*y) + 8*x^2 + 3 := by
  have h₂ : y^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg y) h 2
  have h₄ : y^4 ≤ 1 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    simpa only [one_pow] using pow_le_pow_left₀ (sq_nonneg _) h₂ 2
  nlinarith only [sq_nonneg (x*y-y^2),mul_le_mul_of_nonneg_left h₂ (sq_nonneg x),h₄]

variable {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
variable (p : Fin m → FinDist P) (f : Fin m → P → ℝ)
variable (hc : ∀ i, (p i).expect (f i) = 0)
include hc

/-- Additivity of the second moment for the centered responses. -/
theorem second (S : Finset (Fin m)) :
    (independentSampleLaw p).expect (fun ω => subtotal f S ω ^ 2) =
      ∑ i ∈ S, (p i).expect (fun t => f i t ^ 2) := by
  induction S using Finset.induction_on with
  | empty => simp [subtotal,Avg.constant]
  | @insert i S hi ih =>
    have hs (ω : Fin m → P) : subtotal f (insert i S) ω ^ 2 =
        subtotal f S ω ^ 2 + 2*(subtotal f S ω ^ 1 * f i (ω i)) + f i (ω i) ^ 2 := by
      rw [subtotal,Finset.sum_insert hi,subtotal]
      ring
    rw [funext hs,Avg.add,Avg.add,Avg.mul,cancel p (f i) (subtotal_uses f S 1) hi (hc i),
      independentSampleLaw_expect_coord p i (fun t => f i t ^ 2),ih,Finset.sum_insert hi]
    ring

variable (hb : ∀ i t, |f i t| ≤ 1)
include hb

/-- Upper bound for the second moment, uniform in the frozen bits. -/
theorem second_le (S : Finset (Fin m)) :
    (independentSampleLaw p).expect (fun ω => subtotal f S ω ^ 2) ≤ S.card := by
  rw [second p f hc]
  have hi (i) : (p i).expect (fun t => f i t ^ 2) ≤ 1 := by
    rw [← Avg.constant (p i) 1]
    refine Avg.mono _ fun t => ?_
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb i t) 2
  exact (Finset.sum_le_sum (s := S) (fun i _ => hi i)).trans_eq (by simp)

/-- Quartic bound for the partial sums, including an empty set. -/
theorem fourth (S : Finset (Fin m)) :
    (independentSampleLaw p).expect (fun ω => subtotal f S ω ^ 4) ≤ 4*(S.card:ℝ)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [subtotal,Avg.constant]
  | @insert i S hi ih =>
    have hs (ω : Fin m → P) : subtotal f (insert i S) ω ^ 4 ≤
        subtotal f S ω ^ 4 + 4*(subtotal f S ω ^ 3 * f i (ω i)) +
          8*subtotal f S ω ^ 2 + 3 := by
      rw [subtotal,Finset.sum_insert hi,add_comm,← subtotal]
      exact quartic _ _ (hb i _)
    refine (Avg.mono (independentSampleLaw p) hs).trans ?_
    rw [Avg.add,Avg.add,Avg.add,Avg.mul,cancel p (f i) (subtotal_uses f S 3) hi (hc i),
      Avg.mul,Avg.constant,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [ih,second_le p f hc hb S]

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
