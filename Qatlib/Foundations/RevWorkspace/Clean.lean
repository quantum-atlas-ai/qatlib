/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-!
# Reversible subroutines and recursive workspace

A clean basis-state subroutine restores its input and scratch registers.
The interface supports sequential reuse and a separate recursive frame.
The frame sum models the workspace recurrence of Theorem 27 of
[AllcockEtAl23] at integer recursion depth.
-/

open scoped BigOperators

namespace Qatlib.Foundations.RevWorkspace.Clean

/-- A basis-state permutation realizing an update on clean scratch space. -/
structure CleanSubroutine {Input Output Work : Type*} (blank : Work)
    (update : Input → Output → Output) where
  run : Input × Output × Work ≃ Input × Output × Work
  run_clean : ∀ i o, run (i, o, blank) = (i, update i o, blank)

variable {Input Output Work Frame : Type*} {blank : Work}
  {f g : Input → Output → Output}

/-- The next call can reuse the same scratch space after a clean call. -/
def CleanSubroutine.then (first : CleanSubroutine blank f) (next : CleanSubroutine blank g) :
    CleanSubroutine blank (fun i o => g i (f i o)) where
  run := first.run.trans next.run
  run_clean i o := by simp only [Equiv.trans_apply, first.run_clean, next.run_clean]

/-- Enlarge the scratch register with a frame untouched by a recursive call. -/
def CleanSubroutine.inFrame (sub : CleanSubroutine blank f) (frame : Frame) :
    CleanSubroutine (blank, frame) f where
  run :=
    { toFun := fun (i, o, w, p) =>
        let (i', o', w') := sub.run (i, o, w)
        (i', o', w', p)
      invFun := fun (i, o, w, p) =>
        let (i', o', w') := sub.run.symm (i, o, w)
        (i', o', w', p)
      left_inv := by
        rintro ⟨i, o, w, p⟩
        change Prod.map id (Prod.map id (fun x => (x, p)))
          (sub.run.symm (sub.run (i, o, w))) = (i, o, w, p)
        rw [Equiv.symm_apply_apply]
        rfl
      right_inv := by
        rintro ⟨i, o, w, p⟩
        change Prod.map id (Prod.map id (fun x => (x, p)))
          (sub.run (sub.run.symm (i, o, w))) = (i, o, w, p)
        rw [Equiv.apply_symm_apply]
        rfl }
  run_clean i o := by
    change Prod.map id (Prod.map id (fun x => (x, frame))) (sub.run (i, o, blank)) = _
    rw [sub.run_clean]
    rfl

/-- Apply a reversible computation to the input and work registers. -/
def onScratch (compute : Input × Work ≃ Input × Work) :
    Input × Output × Work ≃ Input × Output × Work where
  toFun := fun (i, o, w) => ((compute (i, w)).1, o, (compute (i, w)).2)
  invFun := fun (i, o, w) => ((compute.symm (i, w)).1, o, (compute.symm (i, w)).2)
  left_inv := by
    rintro ⟨i, o, w⟩
    change ((compute.symm (compute (i, w))).1, o, (compute.symm (compute (i, w))).2) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨i, o, w⟩
    change ((compute (compute.symm (i, w))).1, o, (compute (compute.symm (i, w))).2) = _
    rw [Equiv.apply_symm_apply]

/-- Add a computed value to the result register without modifying its source. -/
def copyToOutput [AddGroup Output] (read : Input × Work → Output) :
    Input × Output × Work ≃ Input × Output × Work where
  toFun := fun (i, o, w) => (i, o + read (i, w), w)
  invFun := fun (i, o, w) => (i, o - read (i, w), w)
  left_inv := by rintro ⟨i, o, w⟩; simp
  right_inv := by rintro ⟨i, o, w⟩; simp

/-- Compute, copy the answer, and uncompute the working registers. -/
def computeCopyUncompute [AddGroup Output] (blank : Work)
    (compute : Input × Work ≃ Input × Work) (read : Input × Work → Output) :
    CleanSubroutine blank (fun i o => o + read (compute (i, blank))) where
  run := ((onScratch compute).trans (copyToOutput read)).trans (onScratch compute).symm
  run_clean i o := by
    change ((compute.symm (compute (i, blank))).1,
      o + read (compute (i, blank)), (compute.symm (compute (i, blank))).2) = _
    rw [Equiv.symm_apply_apply]

/-- The sum of the live frames on a recursion path plus its base workspace. -/
def workspace (base : ℕ) (frame : ℕ → ℕ) : ℕ → ℕ
  | 0 => base
  | k + 1 => workspace base frame k + frame k

/-- The workspace recurrence in Theorem 27, with depth used as the size index. -/
theorem workspace_eq_sum (base : ℕ) (frame : ℕ → ℕ) (depth : ℕ) :
    workspace base frame depth = base + ∑ k ∈ Finset.range depth, frame k := by
  induction depth with
  | zero => simp [workspace]
  | succ k ih => simp [workspace, ih, Finset.sum_range_succ, Nat.add_assoc]

/-- The input remains resident alongside the live frames in the QRAG allocation. -/
theorem total_workspace_eq_sum (input base : ℕ) (frame : ℕ → ℕ) (depth : ℕ) :
    input + workspace base frame depth = input + base + ∑ k ∈ Finset.range depth, frame k := by
  rw [workspace_eq_sum, Nat.add_assoc]

end Qatlib.Foundations.RevWorkspace.Clean
