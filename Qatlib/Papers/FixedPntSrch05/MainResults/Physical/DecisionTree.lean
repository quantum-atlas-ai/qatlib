/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ProbabilityDegree
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.HardSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adaptive classical search with an output item at every leaf

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
An independent bound for the query model used here. The cited lower bound in
reference [6] of v1 is attributed separately by the authors.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
variable [DecidableEq I] {u v : Finset I → ℂ}

namespace Degree

/-- One deterministic tree per choice of an independent random seed.
Branches correspond to unmarked and marked responses, respectively. -/
inductive Tree (I : Type)
  /-- Return one item, not necessarily an item previously checked. -/
  | emit (i : I)
  /-- Query one item, then continue on the corresponding subtree. -/
  | test (i : I) (no yes : Tree I)

/-- Maximum number of tests, allowing differently sized subtrees. -/
def tests : Tree I → ℕ
  | .emit _ => 0
  | .test _ no yes => max (tests no) (tests yes) + 1

/-- Execute a decision tree against the given set of unmarked items. -/
def returned (T : Finset I) : Tree I → I
  | .emit i => i
  | .test i no yes => if i ∈ T then returned T no else returned T yes

/-- Failure indicator, including any untested output. -/
def miss (w : Tree I) (T : Finset I) : ℂ := bit (returned T w) T

/-- An adaptive classical test adds just one degree, because the two
outcome branches are never multiplied together. -/
theorem branch (i : I) (x y : Tree I) :
    miss (.test i x y) = bit i * (miss x - miss y) + miss y := by
  funext T
  by_cases h : i ∈ T <;> simp [miss,returned,bit,h]

/-- Any adaptive tree of depth q has failure polynomial degree at most q+1. -/
theorem tree_degree (w : Tree I) : miss w ∈ level I (tests w + 1) := by
  induction w with
  | emit i => exact input i
  | test i x y hx hy =>
    let k := max (tests x) (tests y) + 1
    have h₁ : miss x ∈ level I k := promote (Nat.succ_le_succ (le_max_left _ _)) hx
    have h₂ : miss y ∈ level I k := promote (Nat.succ_le_succ (le_max_right _ _)) hy
    have hp := product (input i) ((level _ _).sub_mem h₁ h₂)
    rw [add_comm] at hp
    rw [branch]
    exact (level I (k+1)).add_mem hp (promote (Nat.le_succ k) h₂)

variable [Fintype J]

/-- Average failure over finitely many random seeds independent of membership. -/
def risk (p : J → ℝ) (w : J → Tree I) (T : Finset I) :=
  ∑ j, p j * (if returned T (w j) ∈ T then 1 else 0)

/-- Randomization preserves the same degree bound. -/
theorem randomized (p : J → ℝ) (w : J → Tree I) (hw : ∀ j, tests (w j) ≤ q) :
    (fun T => (risk p w T : ℂ)) ∈ level I (q+1) := by
  have he : (fun T => (risk p w T : ℂ)) = ∑ j, (p j : ℂ) • miss (w j) := by
    funext T
    simp [risk,Finset.sum_apply,miss,bit,apply_ite Complex.ofReal]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => (level I _).smul_mem _
    (promote (Nat.succ_le_succ (hw j)) (tree_degree (w j)))

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
