/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Loops
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One counted pass with shared path weights

A pass has t output entries. The complete factor and exponential are
evaluated once per path. The row loop reuses these scalars and the
level computed by a single scan. Charge the bit accesses for producing
the path, the level scan, the scalar loops and each row update.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

variable {t : ℕ} (β γ : Fin p → ℝ) (M : Fin p → Fin p → ℂ)

/-- Cell count for a single visit, including one final product. -/
def cells (p t : ℕ) :=
  (p+t+1) + p + (2*p+1) + (t + t*(t+1) + 1) + 1 + t

def entry (h : t ≤ p) (g : Bits p → ℕ → Fin t → ℂ) (a : Bits p) : (Fin t → ℂ) × ℕ :=
  let l := T a
  let x := factor β a
  let y := message γ a M h
  let w := x.1 * y.1
  ((fun r => w * g a l r),(p+t+1) + p + x.2 + y.2 + 1 + t)

theorem entry_spec (h : t ≤ p) (g : Bits p → ℕ → Fin t → ℂ)
    {a : Bits p} (ha : T a ≤ t) :
    entry β γ M h g a =
      ((fun r => placedWeight β γ M a * g a (T a) r),cells p t) := by
  rw [entry,factor_spec,message_spec γ a M h ha]
  rfl

/-- Accumulate the entire column and the cost in the same traversal. -/
def pass (h : t ≤ p) (g : Bits p → ℕ → Fin t → ℂ) :=
  stream p t (fun a x => x + entry β γ M h g a) 0

private theorem sum_pair (u : Finset (Bits p)) (g : Bits p → Fin t → ℂ) (k : ℕ) :
    ∑ a ∈ u, (g a,k) = (∑ a ∈ u, g a,u.card * k) := by
  induction u using Finset.induction_on with
  | empty => simp; rfl
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,Finset.card_insert_of_notMem ha,ih,
      Nat.succ_mul,add_comm (u.card * k)]
    rfl

theorem pass_spec (h : t ≤ p) (g : Bits p → ℕ → Fin t → ℂ) :
    pass β γ M h g =
      (∑ a ∈ histories p t, fun r => placedWeight β γ M a * g a (T a) r,
        (histories p t).card * cells p t) := by
  rw [pass,stream_sum h _ (entry β γ M h g) (fun _ _ => rfl),zero_add,← sum_pair]
  exact Finset.sum_congr rfl fun a ha => entry_spec β γ M h g (Finset.mem_filter.mp ha).2

def column (s : Fin p) :=
  pass β γ M s.isLt.le (fun a l r =>
    if l = 0 ∨ r.val < l then zz (a (left (Fin.castLE s.isLt.le r))) (a (left s)) else 0)

theorem column_spec (s : Fin p) :
    column β γ M s =
      ((fun r => updates β γ M s (Fin.castLE s.isLt.le r)),(histories p s.val).card * cells p s.val) := by
  rw [column,pass_spec]
  congr 1
  funext r
  rw [Finset.sum_apply,updates,Finset.sum_apply]
  rfl

def last :=
  pass β γ M le_rfl (fun a _ r => zz (a (middle p)) (a (left r)))

theorem last_spec :
    last β γ (place β γ p) = (center β γ, (histories p p).card * cells p p) := by
  rw [last,pass_spec]
  rfl

theorem cells_bound (p t : ℕ) : cells p t ≤ 5 * (p + (t+1)^2) := by
  unfold cells
  nlinarith [Nat.zero_le (t^2)]

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
