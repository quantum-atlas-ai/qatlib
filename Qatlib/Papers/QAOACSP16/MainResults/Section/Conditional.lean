/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.SquareTail
public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conditioning the partition on a designated greedy variable

Overwriting its bit with true realizes the conditional distribution.
Forgetting to condition loses a factor two in the expected count.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Partition

open PredicateFour.CSPModel PredicateFour.Typicality TypicalQaoa.QaoaState
open Greedy Dependence

variable {V : Type} [Fintype V] [DecidableEq V] {m k : ℕ}

/-- Both standard uniform expectation conventions coincide. -/
theorem normalized (f : (V → Bool) → ℝ) : uniformCube.expect f = uniformExpect f := by
  rw [uniformCube_expect,uniformExpect]
  ring

/-- The law of the partition when j belongs to the greedy group. -/
theorem conditioning (j : V) (f : (V → Bool) → ℝ) :
    (uniformExpect fun r => f (Function.update r j true)) =
      2 * uniformExpect (fun r => if r j then f r else 0) := by
  let h (r : V → Bool) := if r j then f r else 0
  have he (r : V → Bool) : f (Function.update r j true) = h r + h (flipAt j r) := by
    unfold h flipAt
    cases hr : r j
    · simp
    · simp only [Bool.not_true,Function.update_self,ite_true,Bool.false_eq_true,
        ite_false,add_zero]
      rw [← hr,Function.update_eq_self]
  change _ = 2*uniformExpect h
  rw [funext he,uniformExpect_add]
  simp only [uniformExpect,sum_flipAt]
  ring

variable (R : Fin m → Finset V) (j : V)

/-- Number of active constraints of j under the conditional mask. -/
def count (r : V → Bool) : ℝ := (active R (Function.update r j true) j).card

omit [Fintype V] in
/-- The group is empty if the designated site stays fixed. -/
theorem empty {r : V → Bool} (hr : r j = false) : active R r j = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have he := active_bit R hi (site R hi)
  simp [hr] at he

/-- The conditional count mean has the coefficient in (6.16). -/
theorem equation616 (hw : ∀ i, (R i).card ≤ k) :
    (2/(2:ℝ)^k) * (atVertex R j).card ≤ uniformExpect (count R j) := by
  have h := average_count R hw j
  rw [normalized] at h
  have he (r : V → Bool) : (if r j then ((active R r j).card:ℝ) else 0) =
      (active R r j).card := by
    cases hr : r j
    · simp [empty R j hr]
    · rfl
  unfold count
  rw [conditioning j (fun r => ((active R r j).card:ℝ)),funext he]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- The conditional square-root count mean from (6.18). -/
theorem equation618 (hw : ∀ i, (R i).card ≤ k) :
    (2/(2:ℝ)^k) * Real.sqrt (atVertex R j).card ≤
      uniformExpect fun r => Real.sqrt (count R j r) := by
  have h := average_root R hw j
  rw [normalized] at h
  have he (r : V → Bool) : (if r j then Real.sqrt (active R r j).card else 0) =
      Real.sqrt (active R r j).card := by
    cases hr : r j
    · simp [empty R j hr]
    · rfl
  unfold count
  rw [conditioning j (fun r => Real.sqrt (active R r j).card),funext he]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end Qatlib.Papers.QAOACSP16.MainResults.Partition
