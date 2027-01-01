/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Commutators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite termination for one conjugating pulse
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


/-- Nilpotence on one specified observable. The index can
depend on the observable and the chosen elementary pulse. -/
def Ends (A B : Operator D) := ∃ j, iterate A j B = 0

/-- The innermost bracket can be taken first. -/
theorem inner_step (A B : Operator D) (j : ℕ) :
    iterate A (j+1) B = iterate A j (ad A B) := by
  unfold iterate
  rw [pow_succ]
  rfl

/-- All orders beyond the first zero are zero. -/
theorem higher {j k : ℕ} (h : iterate A j B = 0) (hle : j ≤ k) :
    iterate A k B = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction l with
  | zero => exact h
  | succ l ih => rw [← Nat.add_assoc,iterate_succ,ih,map_zero]

/-- The derivation rule preserves local nilpotence under
multiplication. A sum of two vanishing orders suffices. -/
theorem product_zero {C : Operator D} (hb : iterate A n B = 0)
    (hc : iterate A m C = 0) : iterate A (n+m) (B*C) = 0 := by
  induction n generalizing B C m with
  | zero =>
    change B = 0 at hb
    rw [hb,zero_mul,map_zero]
  | succ n ih =>
    induction m generalizing C with
    | zero =>
      change C = 0 at hc
      rw [hc,mul_zero,map_zero]
    | succ m jh =>
      rw [show n+1+(m+1) = (n+(m+1))+1 by omega,inner_step,derivation,map_add]
      have h₁ := ih ((inner_step A B n).symm.trans hb) hc
      have h₂ := jh ((inner_step A C m).symm.trans hc)
      rw [show n+1+m = n+(m+1) by omega] at h₂
      rw [h₁,h₂,add_zero]

/-- Every polynomial observable has a finite commutator chain
with a fixed elementary pulse. This does not assert finite Lie
dimension for the pair of pulses. -/
theorem Direction.ends (h : Direction x p q A) (hc : Relation x p)
    (hq : 2 ≤ q) (hb : Weighted x p q n B) : Ends A B := by
  induction hb with
  | zero => exact ⟨0,rfl⟩
  | one =>
    refine ⟨1,?_⟩
    rw [iterate_succ]
    change A*1 - 1*A = 0
    rw [mul_one,one_mul,sub_self]
  | pos =>
    refine ⟨2,?_⟩
    rw [iterate_succ,iterate_succ]
    exact (h.position hc hq).2
  | mom =>
    refine ⟨2,?_⟩
    rw [iterate_succ,iterate_succ]
    exact (h.momentum hc hq).2
  | add _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨max a b,by rw [map_add,higher ha (le_max_left a b),higher hb (le_max_right a b),add_zero]⟩
  | @scale c n Y _ ih =>
    obtain ⟨a,ha⟩ := ih
    have hs (k : ℕ) : iterate A k (c • Y) = c • iterate A k Y := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ,ih,right_scalar,iterate_succ]
    exact ⟨a,by rw [hs,ha,smul_zero]⟩
  | mul _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,product_zero ha hb⟩
  | relax _ _ ih => exact ih

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
