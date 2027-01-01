/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Regimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The weighted Weyl algebra for the anharmonic splitting
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}


/-- The filtered Weyl algebra on the given domain. The
weights of position and momentum are two and q respectively.
Finite products keep the indicated order. -/
inductive Weighted (x p : Operator D) (q : ℕ) : ℕ → Operator D → Prop
  /-- The zero polynomial has every weight bound. -/
  | zero (n : ℕ) : Weighted x p q n 0
  /-- The identity has weight zero. -/
  | one : Weighted x p q 0 1
  /-- The position has weight two. -/
  | pos : Weighted x p q 2 x
  /-- The momentum has weight q. -/
  | mom : Weighted x p q q p
  /-- A sum preserves a common upper bound. -/
  | add {n : ℕ} {A B : Operator D} : Weighted x p q n A → Weighted x p q n B → Weighted x p q n (A+B)
  /-- Scalar multiplication preserves the weight bound. -/
  | scale (c : ℂ) {n : ℕ} {A : Operator D} : Weighted x p q n A → Weighted x p q n (c • A)
  /-- Multiplication adds weights. -/
  | mul {n m : ℕ} {A B : Operator D} : Weighted x p q n A → Weighted x p q m B → Weighted x p q (n+m) (A*B)
  /-- The filtration is increasing. -/
  | relax {n m : ℕ} {A : Operator D} : n ≤ m → Weighted x p q n A → Weighted x p q m A

/-- A negative has the same weight bound. -/
theorem Weighted.neg (h : Weighted x p q n A) : Weighted x p q n (-A) := by
  simpa using h.scale (-1)

/-- A real scalar is also permitted in this complex algebra. -/
theorem Weighted.real (h : Weighted x p q n A) (c : ℝ) : Weighted x p q n (c • A) := by
  rw [← Complex.coe_smul]
  exact h.scale _

/-- Any finite sum preserves a common weight bound. -/
theorem Weighted.sum {ι : Type} (s : Finset ι) (f : ι → Operator D)
    (h : ∀ i ∈ s, Weighted x p q n (f i)) : Weighted x p q n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

/-- A pure position power belongs to the indicated piece. -/
theorem Weighted.position_pow (k : ℕ) : Weighted x p q (2*k) (x^k) := by
  induction k with
  | zero => rw [mul_zero,pow_zero]; exact .one
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ]
    exact ih.mul .pos

/-- The two physical pulse directions, allowing arbitrary
coefficients so that fractional and reversed pulses qualify. -/
def Direction (x p : Operator D) (q : ℕ) (A : Operator D) :=
  ∃ c : ℂ, A = c • (p*p) ∨ A = c • (x^q)

/-- Both allowed directions have weight at most twice q. -/
theorem Direction.degree (h : Direction x p q A) : Weighted x p q (2*q) A := by
  obtain ⟨c,rfl|rfl⟩ := h
  · rw [two_mul]
    exact .scale _ (.mul .mom .mom)
  exact .scale _ (.position_pow _)

/-- Real rescaling leaves the allowed set of directions invariant. -/
theorem Direction.scale (h : Direction x p q A) (a : ℝ) : Direction x p q (a • A) := by
  obtain ⟨c,h⟩ := h
  refine ⟨(a:ℂ)*c,?_⟩
  rw [← Complex.coe_smul,mul_smul,mul_smul]
  exact h.imp (congrArg _) (congrArg _)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
