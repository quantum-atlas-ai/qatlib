/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LogicPrefixes
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LogicSuffix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Selecting a suffix function from a shared table of bits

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

/-- Merge one prefix match and its suffix function per row. -/
theorem merge (hc : Constants A) (x : I → Reg p) (y : I → Reg a)
    (ha : addresses x ⊆ A) (hb : functions y ⊆ A) (f : Reg p → Reg a → Bool)
    (s : Finset (Reg p)) :
    Has A (fun i => decide (∃ j ∈ s, x i = j ∧ f j (y i) = true)) (s.card*2) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_mul]
    exact (available (hc false)).iff (by simp)
  | @insert j s hj ih =>
    have h₁ : (fun i => decide (x i = j)) ∈ A := ha ⟨j,rfl⟩
    have h₂ : (fun i => f j (y i)) ∈ A := hb ⟨f j,rfl⟩
    have h : Has A (fun i => decide (x i = j) && f j (y i)) 1 :=
      Net.cell h₁ h₂ Bool.and
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul,show s.card*2+2 = s.card*2+1+1 by omega]
    apply (ih.binary h Bool.or).iff
    intro i
    by_cases he : x i = j <;> simp [he,hj]

/-- One Boolean output for arbitrary fields of lengths p and a. The same suffix
computation is reused by every matching row, at no extra cell cost. -/
theorem join (hc : Constants A) (x : I → Reg p) (y : I → Reg a)
    (hx : bits x ⊆ A) (hy : bits y ⊆ A) (f : Reg p → Reg a → Bool) :
    Has A (fun i => f (x i) (y i)) (2*2^p + 6*2^(2^a) + 2^p*2) := by
  let B := A ∪ (addresses x ∪ functions y)
  have h := merge (A:=B) (fun b => Or.inl (hc b)) x y
    (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h)) f Finset.univ
  rw [Finset.card_univ,address_card] at h
  exact ((all_addresses hc x hx).both (all_functions hc y hy)).chain
    (h.iff (by simp))

/-- The cost at the chosen split, with a common allowance for every table. -/
theorem combine (hc : Constants A) (x : I → Reg p) (y : I → Reg a)
    (hx : bits x ⊆ A) (hy : bits y ⊆ A) (f : Reg p → Reg a → Bool) (hp : 2^a ≤ p) :
    Has A (fun i => f (x i) (y i)) (10*2^p) := by
  refine (join hc x y hx hy f).mono ?_
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  omega

end TableLogic

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
