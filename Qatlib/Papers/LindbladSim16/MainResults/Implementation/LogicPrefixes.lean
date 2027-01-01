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
# All equality tests in a single shared binary tree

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

/-- A single full address test costs one cell when all shorter tests are known. -/
theorem add_digit {x : I → Reg (n+1)} (hx : bits x ⊆ A) (j : Reg (n+1)) :
    Has (A ∪ addresses (suffix x)) (fun i => decide (x i = j)) 1 := by
  let u := fun i => decide (suffix x i = fun r => j r.succ)
  have hu : u ∈ A ∪ addresses (suffix x) := Or.inr ⟨_,rfl⟩
  have hb : (fun i => x i 0) ∈ A ∪ addresses (suffix x) := Or.inl (first hx)
  have hc : Has (A ∪ addresses (suffix x))
      (fun i => u i && decide (x i 0 = j 0)) 1 :=
    Net.cell hu hb (fun p q => p && decide (q = j 0))
  apply hc.iff
  intro i
  simp only [u,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hs,hb'⟩
    funext k
    cases k using Fin.cases with
    | zero => exact hb'
    | succ k => exact congrFun hs k
  · intro he
    exact ⟨funext fun k => congrFun he k.succ,congrFun he 0⟩

/-- Every equality test on p bits, including all negative literals, with
two times the number of assignments as a safe cell budget. -/
theorem all_addresses (hc : Constants A) (x : I → Reg p) (hx : bits x ⊆ A) :
    Net A (addresses x) (2*2^p) := by
  induction p with
  | zero =>
    refine (Net.subset ?_).increase (Nat.zero_le _)
    rintro _ ⟨j,rfl⟩
    have he : (fun i => decide (x i = j)) = fun _ => true := by
      funext i
      exact decide_eq_true (Subsingleton.elim _ _)
    dsimp only
    rw [he]
    exact hc true
  | succ p ih =>
    have hf := fan _ (add_digit hx)
    rw [address_card] at hf
    refine ((ih (suffix x) (suffix_bits hx)).chain hf).increase ?_
    rw [pow_succ]
    omega

end TableLogic

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
