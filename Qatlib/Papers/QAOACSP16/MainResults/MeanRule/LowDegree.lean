/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Singleton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The contribution at a site of small positive degree

A partition exposing only one incident clause leaves the centered
sign rule unambiguous at nonzero derivatives. All other mask events
have nonnegative average over the independently sampled predicates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Greedy Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (j : V) (b : V → Bool) {k : ℕ}
variable (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
variable (hw : F.BoundedArity k) (h₂ : ∀ i, 2 ≤ (F.scope i).card)
variable (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0)
include hb hw h₂ htop

/-- On a mask with exactly one active label at j there is a uniform
gain after averaging the frozen bits and that table. -/
theorem isolated {r : V → Bool} {i : Fin F.m} (hr : active F.scope r j = {i})
    (hj : j ∈ F.scope i) :
    1/(4:ℝ)^k ≤ uniformCube.expect (fun x => response F j r x b) := by
  refine (incidence_floor F j hb hw h₂ htop i hj).trans ?_
  refine Avg.mono _ fun x => ?_
  let f (t : P) := gradient F j x i t * Smooth.sign (b j) (centered F j x i t)
  rw [score_eq,hr,Smooth.score]
  simp only [subtotal,Finset.sum_singleton]
  refine le_trans ?_ (independentSampleLaw_expect_coord
    (fun _ : Fin F.m => F.law) i f).symm.le
  exact Avg.mono _ fun t => single (F.pred i t) j (hb i t)
    (by rw [F.pred_scope];exact hj) (by rw [F.pred_scope];exact h₂ i)
    (by rw [F.pred_scope];exact htop i t) x (b j)

/-- A positive bound with dependence on the local degree. This will
be used only below a threshold depending on k. -/
theorem local_gain (ht : F.Typical) (hd : Function.Injective F.scope)
    (hn : (atVertex F.scope j).Nonempty) :
    (1/(4:ℝ)^k) * (1/2^(k+(atVertex F.scope j).card)) ≤ gain F j b := by
  obtain ⟨i,B,y,hj,hB,hy⟩ := isolate F.scope j hw hd hn
  have h (r : V → Bool) : (1/(4:ℝ)^k) * (if matchOn B y r then 1 else 0) ≤
      uniformCube.expect (fun x => response F j r x b) := by
    split
    · next hr => rw [mul_one]; exact isolated F j b hb hw h₂ htop (hy r hr) hj
    rw [mul_zero]
    exact (Avg.constant uniformCube 0).ge.trans
      (Avg.mono _ fun x => response_nonnegative F j r x b ht hb)
  have he := Avg.mono uniformCube h
  rw [Avg.mul] at he
  exact (mul_le_mul_of_nonneg_left (match_lower hB y) (by positivity)).trans he

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
