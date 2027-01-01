/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Levels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normal ordering without growth in the assigned weight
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
variable {E : ℝ → Set D} {s u : ℝ} {g : Flow D}


namespace EvenPower
variable {d l : ℕ}


/-- An ordered Weyl polynomial, with all momenta to the left
of the pure position powers and a bound on the total weight. -/
inductive Ordered (x p : Operator D) (q : ℕ) : ℕ → Operator D → Prop
  /-- Zero fits every weight bound. -/
  | zero (n : ℕ) : Ordered x p q n 0
  /-- Position powers are already ordered. -/
  | power (j : ℕ) : Ordered x p q (2*j) (x^j)
  /-- Left multiplication by momentum preserves the order. -/
  | momentum {n : ℕ} {Y : Operator D} :
      Ordered x p q n Y → Ordered x p q (q+n) (p*Y)
  /-- Addition at a common weight. -/
  | add {n : ℕ} {Y Z : Operator D} :
      Ordered x p q n Y → Ordered x p q n Z → Ordered x p q n (Y+Z)
  /-- Multiplication by a complex constant. -/
  | scale (c : ℂ) {n : ℕ} {Y : Operator D} :
      Ordered x p q n Y → Ordered x p q n (c • Y)
  /-- Increasing the weight is allowed. -/
  | relax {n m : ℕ} {Y : Operator D} :
      n ≤ m → Ordered x p q n Y → Ordered x p q m Y

/-- Forgetting the special order preserves the assigned weight. -/
theorem Ordered.weighted (h : Ordered x p q n A) : Weighted x p q n A := by
  induction h with
  | zero => exact .zero _
  | power => exact .position_pow _
  | momentum _ ih => exact .mul .mom ih
  | add _ _ ih jh => exact ih.add jh
  | scale c _ ih => exact ih.scale _
  | relax hn _ ih => exact .relax hn ih

/-- Moving one position past a momentum costs only the
scalar commutator, which has smaller weight. -/
theorem Ordered.position (h : Ordered x p q n A) (hc : Relation x p) :
    Ordered x p q (2+n) (x*A) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero _
  | power j =>
    rw [← pow_succ',show 2+2*j = 2*(j+1) by omega]
    exact .power _
  | @momentum k Y hy ih =>
    have he : x*p = p*x + Complex.I • (1:Operator D) := by
      rw [← show ad x p = _ from hc]
      change x*p = p*x + (x*p-p*x)
      abel
    rw [← mul_assoc,he,add_mul,mul_assoc,smul_mul_assoc,one_mul]
    exact .add (.relax (by omega) (.momentum ih)) (.relax (by omega) (.scale _ hy))
  | add _ _ ih jh => rw [mul_add]; exact ih.add jh
  | scale c _ ih => rw [mul_smul_comm]; exact ih.scale c
  | relax _ _ ih => exact .relax (by omega) ih

/-- Left multiplication by any position power. -/
theorem Ordered.positions (h : Ordered x p q n A) (hc : Relation x p) (j : ℕ) :
    Ordered x p q (2*j+n) (x^j*A) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ',mul_assoc,show 2*(j+1)+n = 2+(2*j+n) by omega]
    exact ih.position hc

/-- Products can be ordered without increasing total weight. -/
theorem Ordered.mul (h : Ordered x p q n A) (hb : Ordered x p q m B) (hc : Relation x p) :
    Ordered x p q (n+m) (A*B) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero _
  | power j => exact hb.positions hc j
  | momentum _ ih => rw [mul_assoc,add_assoc]; exact .momentum ih
  | add _ _ ih jh => rw [add_mul]; exact ih.add jh
  | scale c _ ih => rw [smul_mul_assoc]; exact ih.scale c
  | relax _ _ ih => exact .relax (by omega) ih

/-- Every filtered polynomial admits an ordered presentation. -/
theorem order (hc : Relation x p) (h : Weighted x p q n A) : Ordered x p q n A := by
  have h₁ : Ordered x p q 0 1 := by simpa using Ordered.power (x:=x) (p:=p) (q:=q) 0
  induction h with
  | zero => exact .zero _
  | one => exact h₁
  | pos => simpa using Ordered.power (x:=x) (p:=p) (q:=q) 1
  | mom => simpa using h₁.momentum
  | add _ _ ih jh => exact ih.add jh
  | scale c _ ih => exact ih.scale c
  | mul _ _ ih jh => exact ih.mul jh hc
  | relax hn _ ih => exact .relax hn ih

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
