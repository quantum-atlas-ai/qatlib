/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Ambient
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Commutator calculus for coupled oscillators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- Bilinearity in the generator argument. -/
theorem left_add (A B C : Operator D) : ad (A+B) C = ad A C + ad B C := by
  simp only [ad,LinearMap.coe_mk,AddHom.coe_mk,add_mul,mul_add]
  abel

/-- Differences in the generator argument. -/
theorem left_sub (A B C : Operator D) : ad (A-B) C = ad A C - ad B C := by
  simp only [ad,LinearMap.coe_mk,AddHom.coe_mk,sub_mul,mul_sub]
  abel

/-- The reversed bracket has the opposite sign. -/
theorem reverse_ad (A B : Operator D) : ad A B = -ad B A := (neg_sub _ _).symm

/-- The diagonal bracket is zero. -/
theorem self_ad (A : Operator D) : ad A A = 0 := sub_self _

/-- A bracket with a fixed generator is a derivation on products. -/
theorem derivation (A B C : Operator D) : ad A (B*C) = ad A B*C + B*ad A C := by
  simp only [ad,LinearMap.coe_mk,AddHom.coe_mk]
  noncomm_ring

/-- Complex constants in the observable can be pulled out even
though the Lie algebra is taken over the reals. -/
theorem right_scalar (A B : Operator D) (z : ℂ) : ad A (z • B) = z • ad A B := by
  simp only [ad,LinearMap.coe_mk,AddHom.coe_mk,mul_smul_comm,smul_mul_assoc,smul_sub]

/-- Complex constants in the generator can be pulled out of the bracket. -/
theorem left_scalar (A B : Operator D) (z : ℂ) : ad (z • A) B = z • ad A B := by
  rw [reverse_ad,right_scalar,← smul_neg,← reverse_ad]

/-- Inner product skew symmetry is preserved under commutators
of operators on the common algebraic domain. -/
theorem skew_bracket {A B : Operator D} (ha : Skew A) (hb : Skew B) :
    Skew (ad A B) := by
  intro u v
  change inner ℂ u (A (B v) - B (A v)) = -inner ℂ (A (B u) - B (A u)) v
  rw [inner_sub_right,inner_sub_left,ha,hb (A u),hb,ha (B u)]
  abel

/-- The zero operator is a skew observable. -/
theorem skew_zero : Skew (0 : Operator D) := by
  intro x y
  simp

/-- The skew symmetry condition is closed under finite sums. -/
theorem skew_sum {I : Type} (s : Finset I) (X : I → Operator D)
    (h : ∀ i ∈ s, Skew (X i)) : Skew (∑ i ∈ s, X i) := by
  intro u v
  rw [LinearMap.sum_apply,LinearMap.sum_apply,inner_sum,sum_inner,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi _ _

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
