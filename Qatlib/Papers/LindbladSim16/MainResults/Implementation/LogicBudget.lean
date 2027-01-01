/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LogicLookup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform Boolean size bound for every truth table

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

/-- Choose the suffix width using only the number of input bits. -/
theorem split_width (hn : 0 < n) :
    ∃ p a : ℕ, n = p+a ∧ 2^a ≤ p ∧ n+1 ≤ 4*2^a := by
  have h : ∃ a : ℕ, n < 4*2^a := by
    refine ⟨n,?_⟩
    have := Nat.lt_two_pow_self (n:=n)
    omega
  let a := Nat.find h
  have hu : n < 4*2^a := Nat.find_spec h
  have hl : 2^a + a ≤ n := by
    cases he : a with
    | zero => simp only [pow_zero,add_zero]; omega
    | succ k =>
      have hk : ¬n < 4*2^k := Nat.find_min h (show k < a by omega)
      have hh := Nat.lt_two_pow_self (n:=k+1)
      rw [pow_succ] at hh ⊢
      omega
  exact ⟨n-a,a,by omega,by omega,by omega⟩

/-- For any fixed input embedding and specified split, every target bit is computable. -/
theorem on_split (e : I ↪ Reg (p+a)) (f : Reg (p+a) → Bool) (hp : 2^a ≤ p) :
    Has (source e) (fun i => f (e i)) (10*2^p) := by
  let x := fun i => (regAppendEquiv p a (e i)).1
  let y := fun i => (regAppendEquiv p a (e i)).2
  have hx : bits x ⊆ source e := by
    rintro _ ⟨j,rfl⟩
    exact Or.inl ⟨j.castAdd a,rfl⟩
  have hy : bits y ⊆ source e := by
    rintro _ ⟨j,rfl⟩
    exact Or.inl ⟨Fin.natAdd p j,rfl⟩
  refine (combine (constants e) x y hx hy
    (fun u v => f ((regAppendEquiv p a).symm (u,v))) hp).eq ?_
  intro i
  exact congrArg f ((regAppendEquiv p a).symm_apply_apply _)

/-- All truth tables admit a common size bound. The register contents may also
be an arbitrary subset of the n-bit words. -/
theorem boolean_size (e : I ↪ Reg n) :
    ∃ k : ℕ, (n+1)*k ≤ 40*2^n ∧ ∀ f : Reg n → Bool,
      Has (source e) (fun i => f (e i)) k := by
  by_cases hn : 0 < n
  · obtain ⟨p,a,rfl,hp,hu⟩ := split_width hn
    refine ⟨10*2^p, (Nat.mul_le_mul_right _ hu).trans_eq ?_,fun f => on_split e f hp⟩
    rw [pow_add]
    ring
  · have he : n = 0 := by omega
    subst n
    refine ⟨0,by simp,fun f => ?_⟩
    exact (available (constants e (f (fun _ => false)))).eq
      (fun _ => congrArg f (Subsingleton.elim _ _))

end TableLogic

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
