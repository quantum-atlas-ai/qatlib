/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Visits
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Depth-first traversal with a running accumulator

The binary recursion passes the accumulator returned by one subtree
directly to the other. No list of histories occurs in the traversal.
The accumulator may include a work counter alongside the column.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


variable {A : Type}

/-- Prepend one bit at a time, without constructing the powerset. -/
def walk : (n : ℕ) → ((Fin n → Bool) → A → A) → A → A
  | 0,g,x => g Fin.elim0 x
  | n+1,g,x =>
    let y := walk n (fun b => g (Fin.cons false b)) x
    walk n (fun b => g (Fin.cons true b)) y

/-- Zero branches first. The positive bits come before the retained
negative bits. The same accumulator is threaded through all passes. -/
def stream (p t : ℕ) (g : Bits p → A → A) (x : A) :=
  let one := fun z x => walk p (fun l => walk t (fun r => g (expand (z,l,r)))) x
  one true (one false x)

variable [AddCommMonoid A]

theorem walk_sum (n : ℕ) (g : (Fin n → Bool) → A → A) (v : (Fin n → Bool) → A)
    (h : ∀ b y, g b y = y + v b) (x : A) : walk n g x = x + ∑ b, v b := by
  induction n generalizing x with
  | zero =>
    rw [walk,h,Fintype.sum_unique]
    exact congrArg (fun b => x + v b) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp v,
      Fintype.sum_prod_type,Fintype.sum_bool,walk]
    rw [ih _ (fun b => v (Fin.cons true b)) (fun b => h _),
      ih _ (fun b => v (Fin.cons false b)) (fun b => h _),add_assoc]
    congr 1
    exact add_comm _ _

theorem stream_sum {t : ℕ} (ht : t ≤ p) (g : Bits p → A → A) (v : Bits p → A)
    (h : ∀ a y, g a y = y + v a) (x : A) :
    stream p t g x = x + ∑ a ∈ histories p t, v a := by
  have step (z : Bool) (y : A) :
      walk p (fun l => walk t (fun r => g (expand (z,l,r)))) y =
        y + ∑ l : Fin p → Bool, ∑ r : Fin t → Bool, v (expand (z,l,r)) := by
    refine walk_sum _ _ _ (fun l u => ?_) y
    exact walk_sum _ _ _ (fun r => h _) u
  rw [← codes_sum ht v]
  simp only [PathCode,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [stream,step,add_assoc]
  congr 1
  exact add_comm _ _

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
