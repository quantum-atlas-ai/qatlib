/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.PairAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fixed-mask group inequality under literal triangle-freeness

The degree bound from the no-triple condition leaves three cases.
The singleton is controlled by strict interior thresholds. The two
label case uses independence and the simultaneous frozen witness.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Arity

open PredicateFour.CSPFamily PredicateFour.Typicality
open Greedy Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (j : V) (b r : V → Bool) {k : ℕ}

/-- The original order of averaging over the tables and then the
frozen assignment equals the order used in the group estimates. -/
theorem order :
    F.instanceLaw.expect (fun ω => uniformCube.expect (fun x => Centered.term F r x b j ω)) =
      uniformCube.expect (fun x => MeanRule.response F j r x b) :=
  Avg.swap F.instanceLaw uniformCube (fun ω x => Centered.term F r x b j ω)

/-- The coefficient in (6.15) may be taken to be 1/(4·4ᵏ) under
the literal additional no-triple condition of reference 5. -/
theorem equation615 (ht : F.Typical)
    (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
    (hw : F.BoundedArity k) (h₂ : ∀ i, 2 ≤ (F.scope i).card)
    (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0)
    (hs : ∀ i t, i ≠ t → (F.scope i ∩ F.scope t).card ≤ 1) (hn : NoTriple F.scope) :
    1/(4*(4:ℝ)^k) * Real.sqrt (active F.scope r j).card ≤
      F.instanceLaw.expect (fun ω => uniformCube.expect (fun x => Centered.term F r x b j ω)) := by
  rw [order]
  have hc := (active_le F.scope r j).trans (degree_two hn j)
  have hr : Real.sqrt (active F.scope r j).card ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,(show ((active F.scope r j).card:ℝ) ≤ 2 by exact_mod_cast hc).trans
      (by norm_num)⟩
  rcases (active F.scope r j).eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty,Nat.cast_zero,Real.sqrt_zero,mul_zero]
    exact (Avg.constant uniformCube _).ge.trans
      (Avg.mono _ fun x => MeanRule.response_nonnegative F j r x b ht hb)
  have hv : 1/2*(1/(4:ℝ)^k) ≤ uniformCube.expect (fun x => MeanRule.response F j r x b) := by
    rcases hc.eq_or_lt with h|h
    · obtain ⟨i,l,hne,hpair⟩ := Finset.card_eq_two.mp h
      exact two_gain F j b ht hb h₂ htop hw hs hne hpair
    · have h₁ : (active F.scope r j).card = 1 := by have := he.card_pos;omega
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h₁
      have hj : j ∈ F.scope i := site F.scope (show i ∈ active F.scope r j by rw [hi];simp)
      exact (mul_le_of_le_one_left (by positivity) (by norm_num : (1:ℝ)/2 ≤ 1)).trans
        (MeanRule.isolated F j b hb hw h₂ htop hi hj)
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans ((le_of_eq (by ring)).trans hv)

end Qatlib.Papers.QAOACSP16.MainResults.Arity
