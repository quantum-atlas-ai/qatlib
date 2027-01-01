/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The weight increment for each elementary commutator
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


/-- The single canonical commutator on a common domain. -/
def Relation (x p : Operator D) := ad x p = Complex.I • (1 : Operator D)

/-- A coordinate commutes with all its powers. -/
theorem ad_power_self (A : Operator D) (k : ℕ) : ad A (A^k) = 0 := by
  change A*A^k - A^k*A = 0
  rw [← pow_succ',← pow_succ,sub_self]

/-- Differentiating a power by the inner derivation of
momentum, in normal order and with no analytic assumption. -/
theorem Relation.power (h : Relation x p) (k : ℕ) :
    ad p (x^(k+1)) = (-Complex.I*((k:ℂ)+1)) • x^k := by
  have hp : ad p x = -Complex.I • (1 : Operator D) := by
    rw [reverse_ad,h,neg_smul]
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ x (k+1),derivation,ih,hp,smul_mul_assoc,mul_smul_comm,
      mul_one,← pow_succ,← add_smul]
    congr 1
    push_cast
    ring

/-- The bracket of the kinetic square with position. -/
theorem Relation.kinetic (h : Relation x p) : ad (p*p) x = (-2*Complex.I) • p := by
  rw [reverse_ad,derivation,h,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    ← add_smul,← neg_smul]
  congr 1
  ring

/-- A pulse commutator raises the weight of position by at
most q−2 and the next commutator vanishes. -/
theorem Direction.position (h : Direction x p q A) (hc : Relation x p) (hq : 2 ≤ q) :
    Weighted x p q (2+(q-2)) (ad A x) ∧ ad A (ad A x) = 0 := by
  obtain ⟨c,rfl|rfl⟩ := h
  · rw [left_scalar,hc.kinetic,right_scalar,right_scalar,left_scalar,reverse_ad,
      derivation,self_ad,zero_mul,mul_zero,add_zero,neg_zero,smul_zero,smul_zero,smul_zero]
    rw [show 2+(q-2) = q by omega]
    exact ⟨.scale _ (.scale _ .mom),rfl⟩
  rw [left_scalar,reverse_ad,ad_power_self,neg_zero,smul_zero,map_zero]
  exact ⟨.zero _,rfl⟩

/-- A pulse commutator raises the weight of momentum by at
most q−2 and the next commutator vanishes. -/
theorem Direction.momentum (h : Direction x p q A) (hc : Relation x p) (hq : 2 ≤ q) :
    Weighted x p q (q+(q-2)) (ad A p) ∧ ad A (ad A p) = 0 := by
  obtain ⟨c,rfl|rfl⟩ := h
  · rw [left_scalar,reverse_ad,derivation,self_ad,zero_mul,mul_zero,add_zero,
      neg_zero,smul_zero,map_zero]
    exact ⟨.zero _,rfl⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  rw [left_scalar,reverse_ad,hc.power,right_scalar,map_neg,right_scalar,left_scalar]
  have hz : ad (x^(k+1)) (x^k) = 0 := by
    change x^(k+1) * x^k - x^k * x^(k+1) = 0
    rw [← pow_add,← pow_add,Nat.add_comm,sub_self]
  rw [hz,smul_zero,smul_zero,neg_zero,smul_zero]
  rw [show k+1+(k+1-2) = 2*k by omega]
  exact ⟨.scale _ (.neg (.scale _ (.position_pow _))),rfl⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
