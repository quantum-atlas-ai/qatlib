/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A terminal inference and a terminal membership test

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Deterministic
variable {n : ℕ}

/-- Scan in increasing order from the position n-k. At the last
position the flag selects testing or inference from uniqueness. -/
def scan (n : ℕ) (testLast : Bool) : ℕ → Tree (n+1)
  | 0 =>
    let r := Tree.report (Fin.last n)
    if testLast then .query (Fin.last n) r r else r
  | k+1 =>
    let i : Fin (n+1) := ⟨n-(k+1),Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    .query i (.report i) (scan n testLast k)

private theorem scan_suffix (b : Bool) (k : ℕ) (hk : k ≤ n) (x : Fin (n+1))
    (hx : n-k ≤ x.val) :
    run (scan n b k) (some x) = (x,min (x.val+1) (n+b.toNat)-(n-k)) := by
  induction k with
  | zero =>
    have he : x = Fin.last n := Fin.ext (by rw [Fin.val_last];omega)
    subst x
    cases b <;> simp [scan,run]
  | succ k ih =>
    let i : Fin (n+1) := ⟨n-(k+1),Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    rw [scan]
    change run (.query i (.report i) (scan n b k)) (some x) = _
    by_cases he : i=x
    · subst x
      simp [run,i]
      omega
    · have ht : n-k ≤ x.val := by
        have h : n-(k+1) ≠ x.val := fun e => he (Fin.ext e)
        omega
      rw [run,ite_eq_right (show some i ≠ some x by simpa using he),ih (by omega) ht]
      simp only [Prod.mk.injEq,true_and]
      omega

/-- The sorted scan uses exactly one query per tested position. -/
theorem scan_test (x : Fin (n+1)) :
    run (scan n true n) (some x) = (x,x.val+1) := by
  rw [scan_suffix true n le_rfl x (by omega)]
  simp [min_eq_left (show x.val+1 ≤ n+1 by omega)]

/-- The promised unique last mark can be reported for free. -/
theorem scan_infer (x : Fin (n+1)) :
    run (scan n false n) (some x) = (x,rankCost x) := by
  rw [scan_suffix false n le_rfl x (by omega)]
  simp [rankCost]

/-- Both choices return the required label on every promised input. -/
theorem scan_valid (n : ℕ) (b : Bool) : Valid (scan n b n) := by
  intro x
  cases b
  · rw [scan_infer]
  · rw [scan_test]

end Deterministic

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
