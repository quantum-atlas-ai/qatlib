/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Edges
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Flip
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A ring with one reversed edge objective

This auxiliary instance rewards equal endpoints at one distinguished
edge and unequal endpoints elsewhere. Flipping an initial segment
of the ring moves the distinguished edge to any desired position.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signed

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Definitions

variable {n : ℕ} (d i : Fin (n+3))

/-- A marked edge rewards agreement. Every other edge rewards disagreement. -/
def reward (x : Fin (n+3) → Bool) : ℝ :=
  if i = d then (1 + parity x s(i,i+1))/2 else (1 - parity x s(i,i+1))/2

/-- The auxiliary objective is a sum of N Boolean terms. -/
def cost (x : Fin (n+3) → Bool) : ℝ := ∑ j, reward d j x

/-- A direct truth table identifies every local satisfaction event. -/
theorem reward_eq (x : Fin (n+3) → Bool) :
    reward d i x = if (x i = x (i+1) ↔ i = d) then 1 else 0 := by
  by_cases hi : i = d
  · subst i
    by_cases hx : x d = x (d+1) <;> norm_num [reward,parity_mk,sgn,hx]
  · by_cases hx : x i = x (i+1) <;> norm_num [reward,parity_mk,sgn,hi,hx]

/-- Changing the sign of one edge adds exactly its parity to the original cut. -/
theorem cost_eq :
    cost d = (fun x => parity x s(d,d+1)) + cut (cycleGraph (n+3)).edgeFinset := by
  funext x
  rw [Pi.add_apply,cost,cut,sum_edges]
  have he (j : Fin (n+3)) :
      reward d j x = (if j = d then parity x s(d,d+1) else 0) +
        (1 - parity x s(j,j+1))/2 := by
    by_cases h : j = d
    · subst j
      rw [reward,ite_eq_left rfl,ite_eq_left rfl]
      ring
    · simp [reward,h]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Flip exactly the vertices up to and including d. -/
def mask (j : Fin (n+3)) := decide (j.val ≤ d.val)

private theorem mask_changes :
    mask d i = mask d (i+1) ↔ (i = d ↔ i = Fin.last (n+2)) := by
  simp only [mask,decide_eq_decide,Fin.val_add_one]
  have hl := Fin.val_last (n+2)
  split <;> omega

private theorem bool_flip (a b c d : Bool) :
    ((if a then !c else c) = (if b then !d else d)) ↔ ((c = d) ↔ a = b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The initial-segment flip moves the exceptional clause from the
closing position to d while preserving each individual payoff. -/
theorem move_reward :
    reward (Fin.last (n+2)) i ∘ flip (mask d) = reward d i := by
  funext x
  rw [Function.comp_apply,reward_eq,reward_eq]
  simp only [flip,Equiv.coe_fn_mk,bool_flip,mask_changes]
  congr 1
  exact propext (by tauto)

/-- The same mask transports the complete objective. -/
theorem move_cost : cost (Fin.last (n+2)) ∘ flip (mask d) = cost d := by
  funext x
  rw [Function.comp_apply,cost,cost]
  exact Finset.sum_congr rfl fun j _ => congrFun (move_reward d j) x

/-- The circuit expectation for a fixed edge does not depend on
where the reversed edge is placed. -/
theorem move_observe {p : ℕ} (β γ : Fin p → ℝ) :
    observe (cost (Fin.last (n+2))) β γ (reward (Fin.last (n+2)) i) =
      observe (cost d) β γ (reward d i) := by
  rw [← flip_observe (mask d),move_cost,move_reward]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signed
