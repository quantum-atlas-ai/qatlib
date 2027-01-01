/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LogicFan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Precomputing all functions of a short suffix

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults.Wires
open Qatlib.Papers.LindbladSim16.MainResults.Boolean
open scoped Classical
variable {I J : Type} {A B : Signals I} {n p a b k : ℕ}


namespace TableLogic

/-- Both restrictions of a truth table can be selected with one Boolean multiplexer. -/
theorem choose_digit {x : I → Reg (n+1)} (hx : bits x ⊆ A) (f : Reg (n+1) → Bool) :
    Has (A ∪ functions (suffix x)) (fun i => f (x i)) 3 := by
  have hv (b : Bool) : (fun i => f (Fin.cons b (suffix x i))) ∈ A ∪ functions (suffix x) :=
    Or.inr ⟨fun t => f (Fin.cons b t),rfl⟩
  have hb : (fun i => x i 0) ∈ A ∪ functions (suffix x) := Or.inl (first hx)
  refine (Has.choose hb (hv true) (hv false)).eq ?_
  intro i
  have hj := congrArg f (join_bits x i)
  cases he : x i 0 <;> simpa only [he,Bool.false_eq_true,ite_false,ite_true] using hj

/-- Each level has at least twice the number of functions of the preceding one. -/
theorem table_growth (n : ℕ) : 2 * 2^(2^n) ≤ 2^(2^(n+1)) := by
  rw [mul_comm,pow_succ (2:ℕ) n,←pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  have : 0 < 2^n := by positivity
  omega

/-- Every function of the suffix bits is computed simultaneously. -/
theorem all_functions (hc : Constants A) (x : I → Reg a) (hx : bits x ⊆ A) :
    Net A (functions x) (6*2^(2^a)) := by
  induction a with
  | zero =>
    refine (Net.subset ?_).increase (Nat.zero_le _)
    rintro _ ⟨f,rfl⟩
    have he : (fun i => f (x i)) = fun _ => f (fun _ => false) :=
      funext fun _ => congrArg f (Subsingleton.elim _ _)
    dsimp only
    rw [he]
    exact hc _
  | succ a ih =>
    have hf := fan _ (choose_digit hx)
    rw [table_card] at hf
    refine ((ih (suffix x) (suffix_bits hx)).chain hf).increase ?_
    have he := table_growth a
    omega

end TableLogic

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
