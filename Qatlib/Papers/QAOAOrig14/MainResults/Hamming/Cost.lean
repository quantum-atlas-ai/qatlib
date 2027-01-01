/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults
public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.CostState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The symmetric minimization instance in Section VI

Page 11 of arXiv:1411.4028v1 specifies Figure 1 of reference [3].
That figure uses q = 3 in arXiv:quant-ph/0201031v1, Eqs. (11)–(15).
Use the exact finite-size cost (13), including its lower-order terms.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

variable {n : ℕ}

/-- The source cost on bit strings. Smaller values are preferable. -/
def cost (z : Fin n → Bool) : ℝ := cost13 3 n (hammingWeight z)

/-- Number of occupied positions other than the distinguished site. -/
def others (i : Fin n) (z : Fin n → Bool) :=
  ∑ j ∈ Finset.univ.erase i, bitToNat (z j)

/-- The Hamming weight splits off any single bit. -/
theorem split_weight (i : Fin n) (z : Fin n → Bool) :
    hammingWeight z = others i z + bitToNat (z i) := by
  rw [hammingWeight,others,Finset.sum_erase_add _ _ (Finset.mem_univ i)]

/-- A configuration on n bits cannot have greater weight. -/
theorem weight_le (z : Fin n → Bool) : hammingWeight z ≤ n := by
  have hb (j) : bitToNat (z j) ≤ 1 := by cases z j <;> simp [bitToNat]
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j
  simpa [hammingWeight] using he

/-- There are at most m occupied spectator sites in a register of size m+1. -/
theorem others_le {m : ℕ} (i : Fin (m+1)) (z : Fin (m+1) → Bool) : others i z ≤ m := by
  have hb (j) : bitToNat (z j) ≤ 1 := by cases z j <;> simp [bitToNat]
  have he := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ => hb j
  simpa [others,Finset.card_erase_of_mem] using he

/-- The spectator count is invariant under the distinguished flip. -/
theorem others_toggle (i : Fin n) (z : Fin n → Bool) : others i (toggle i z) = others i z := by
  exact Finset.sum_congr rfl fun j hj => by
    simp only [toggle,Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Increasing the distinguished bit changes the cost by the net
contribution of all triples involving that bit. -/
def increment (m w : ℝ) := 3/2 * (m-w) * (m-w-1) - 2*w*(m-w)

/-- Exact finite difference, with m spectator sites. -/
theorem difference (m w : ℕ) :
    cost13 3 (m+1) (w+1) - cost13 3 (m+1) w = increment m w := by
  unfold cost13 increment
  push_cast
  ring

/-- The oriented difference needed by the density kernel, retaining
the sign convention of the minimizing example. -/
theorem flipped {m : ℕ} (i : Fin (m+1)) (z : Fin (m+1) → Bool) :
    cost z - cost (toggle i z) = -spin (z i) * increment m (others i z) := by
  rw [cost,cost,split_weight i,split_weight i (toggle i z),others_toggle]
  have he : toggle i z i = !(z i) := by simp [toggle]
  rw [he,← difference]
  cases z i <;> simp [bitToNat,spin]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming
