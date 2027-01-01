/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BitLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Metropolis updates on the bush of implications

Equations (34) and (35) of arXiv:quant-ph/0201031v1 distinguish one
root bit from n leaves. The proposal sequence includes root flips,
leaf flips, and arbitrary repeated choices. The event of interest
is visiting the unique zero of the original cost.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Bush

open Finset
open scoped Classical
variable {n : ℕ}

/-- One root and n ordinary bits. -/
abbrev State (n : ℕ) := Bool × Bits n

/-- A root proposal uses none, a leaf proposal uses its index. -/
abbrev Trial (n : ℕ) := Choice (Option (Fin n))

/-- The proposed state changes the chosen bit only. -/
def proposal : Option (Fin n) → State n → State n
  | none, (b,z) => (!b,z)
  | some i, (b,z) => (b,flip i z)

/-- The full finite energy includes the one-unit root penalty. -/
def energy (z : State n) : ℝ := bushCost n z.1 (hammingWeight z.2)

/-- The desired outcome has the root and every leaf set to one. -/
def goal (z : State n) : Prop := z.1 = true ∧ hammingWeight z.2 = n

/-- A visit to the target is equivalent to a zero value of Eq. (34). -/
theorem goal_iff (z : State n) : goal z ↔ energy z = 0 := by
  rcases z with ⟨b,z⟩
  cases b
  · simp [goal,energy,bushCost]
  · simp [goal,energy,bushCost,sub_eq_zero]
    exact eq_comm

/-- The probability of a visit at or before the last scheduled proposal. -/
def success (l : List (Trial n)) (b : Bool) (z : Bits n) : ℝ :=
  hit (step energy proposal) goal l (b,z)

/-- The first-passage calculation includes rejected proposals. -/
theorem success_bounds (l : List (Trial n)) (b : Bool) (z : Bits n) :
    success l b z ∈ Set.Icc (0:ℝ) 1 :=
  hit_bounds (step_bounded energy proposal) goal l _

/-- A proposal at a leaf never changes the energy when the root is off. -/
theorem leaf_off (l : List (Trial n)) (b : Bath) (i : Fin n) (z : Bits n) :
    success (⟨some i,b⟩::l) false z = success l false (flip i z) := by
  have hg : ¬goal (false,z) := by simp [goal]
  rw [success,hit,ite_eq_right hg,step]
  exact propose_down b _ (show energy (proposal (some i) (false,z)) ≤ energy (false,z) by
    simp [proposal,energy,bushCost])

/-- The uniform leaf law is invariant under any fixed leaf flip. -/
theorem leaf_uniform (l : List (Trial n)) (b : Bath) (i : Fin n) :
    avg (fair n) (success (⟨some i,b⟩::l) false) = avg (fair n) (success l false) := by
  unfold avg
  apply Fintype.sum_equiv (flipPerm i)
  intro z
  rw [fair_mass,fair_mass,leaf_off]
  rfl

/-- All n+1 coordinates start independently fair in Section 3. -/
def initial (l : List (Trial n)) :=
  (avg (fair n) (success l false) + avg (fair n) (success l true)) / 2

/-- Uniform averaging over the entire n+1 bit cube gives exactly the
same value as conditioning first on the root. -/
theorem initial_eq (l : List (Trial n)) :
    initial l = ∑ z : State n, (1/2:ℝ)^(n+1) * success l z.1 z.2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [initial,avg,fair_mass,pow_succ,← mul_sum]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Bush
