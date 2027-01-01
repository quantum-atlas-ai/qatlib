/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.All
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parallel Boolean signals sharing the same record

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

/-- Output all wires indexed by a finite input-independent set of labels. -/
theorem fan [Fintype J] (f : J → I → Bool) (hf : ∀ j, Has A (f j) k) :
    Net A (Set.range f) (Fintype.card J * k) := by
  refine (Net.all (fun j => {f j}) hf).right ?_
  rintro _ ⟨j,rfl⟩
  exact Set.mem_iUnion.mpr ⟨j,rfl⟩

/-- Read the first bit of a nonempty control field. -/
theorem first {x : I → Reg (n+1)} (h : bits x ⊆ A) : (fun i => x i 0) ∈ A :=
  h ⟨0,rfl⟩

/-- The shortened field still uses exactly the same source bits. -/
def suffix (x : I → Reg (n+1)) (i : I) : Reg n := fun j => x i j.succ

theorem suffix_bits {x : I → Reg (n+1)} (h : bits x ⊆ A) : bits (suffix x) ⊆ A := by
  rintro _ ⟨j,rfl⟩
  exact h ⟨j.succ,rfl⟩

/-- Restoring a separated first bit is lossless. -/
theorem join_bits (x : I → Reg (n+1)) (i : I) :
    Fin.cons (x i 0) (suffix x i) = x i := by
  funext j
  cases j using Fin.cases <;> simp [suffix]

/-- All assignments on n wires, with one output bit per equality test. -/
def addresses (x : I → Reg n) : Signals I :=
  Set.range fun j : Reg n => fun i => decide (x i = j)

/-- All possible Boolean functions of a shorter input field. -/
def functions (x : I → Reg n) : Signals I :=
  Set.range fun f : Reg n → Bool => fun i => f (x i)

theorem address_card (n : ℕ) : Fintype.card (Reg n) = 2^n := by
  simp [Reg]

theorem table_card (n : ℕ) : Fintype.card (Reg n → Bool) = 2^(2^n) := by
  rw [Fintype.card_fun,address_card,Fintype.card_bool]

end TableLogic

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
