/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Likelihood
public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Prefix

@[expose] public section

/-!
# A bounded count and independent slots as a coherent proposal
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

/-- One bounded count followed by h independently prepared slots.
The labels in the unused slots can be retained throughout the circuit. -/
abbrev Sample (X : Type) (r h : ℕ) := Fin (h+1) × (Fin h → Fin r × X)

/-- The initial slots selected by the count register. -/
def used (s : Sample X r h) := active (Nat.le_of_lt_succ s.1.isLt) s.2

/-- A valid sample has no collisions in its active prefix. -/
def keep (z : X) (s : Sample X r h) := Valid z (used s)

/-- Logical output of the fixed-size sampling register. -/
def output (z : X) (s : Sample X r h) := decode z (Nat.le_of_lt_succ s.1.isLt) (used s)

/-- Joint weight of a count and h independent slots. -/
def base (v : Fin r × X → ℝ) (F : ℕ → ℝ) (s : Sample X r h) :=
  F s.1 * ∏ j, v (s.2 j)

open scoped Classical

variable [Fintype X] (v : Fin r × X → ℝ) (hv : ∑ a, v a = 1)
  (F : ℕ → ℝ) (x : Small z r h)

include hv

theorem at_count (i : Fin (h+1)) :
    (∑ p : Fin h → Fin r × X,
      if keep z (i,p) ∧ output z (i,p) = x then base v F (i,p) else 0) =
      if (support x).card = i.val then F i * (i.val.factorial * likelihood v x) else 0 := by
  let hk := Nat.le_of_lt_succ i.isLt
  let g := fun a : Fin i.val → Fin r × X => if Valid z a ∧ decode z hk a = x then (1:ℝ) else 0
  calc
    _ = F i * ∑ p : Fin h → Fin r × X, (∏ j, v (p j)) * g (active hk p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [g,base,keep,output,used]
    _ = _ := by
      rw [active_iid hk v hv g]
      simp only [g,mul_ite,mul_one,mul_zero]
      rw [list_sum v x hk,mul_ite,mul_zero]

theorem grouped :
    (∑ s : Sample X r h, if keep z s ∧ output z s = x then base v F s else 0) =
      F (support x).card * ((support x).card.factorial * likelihood v x) := by
  rw [Fintype.sum_prod_type]
  simp only [at_count v hv F x]
  let i : Fin (h+1) := ⟨(support x).card,Nat.lt_succ_of_le (support_card x)⟩
  rw [Finset.sum_eq_single i]
  · simp [i]
  · intro j _ hj
    exact ite_eq_right (fun he => hj (Fin.ext he.symm))
  · simp

end Qatlib.Papers.LindbladSim16.MainResults.Draw
