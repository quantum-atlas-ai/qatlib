/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Entries

@[expose] public section

/-!
# The last central cost bond

The mixed terms include a single spin flip at the marked edge. Its
phase contributes the cross terms in X and the identity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

namespace Transfer

open Definitions
open Message (spin middle left right)
open scoped ComplexConjugate

open Complex (I)

/-- Entrywise contraction of two one-site tables. -/
def pairSum (A B : Index → ℂ) := ∑ a, A a * B a

/-- Separate the second central cost phase into products of single-site sums. -/
theorem channel (t : ℝ) (A B : Index → ℂ) :
    ∑ a, ∑ b, A a * B b * factor t a b =
      pairSum A one * pairSum B one + pairSum A x * pairSum B x +
      Real.cos t * (pairSum A one * pairSum B x + pairSum A x * pairSum B one) +
      Real.sin t * (pairSum A z * pairSum B y + pairSum A y * pairSum B z) := by
  simp only [pairSum,Finset.sum_mul_sum]
  simp only [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [factor_basis]
  ring

variable (β γ : Fin 2 → ℝ) (a : Index)

/-- Endpoint table for the first pair after eliminating the second pair. -/
def endpoint (F : Index → ℂ) := dress (β 0) (γ 0) (γ 1) a F

private theorem weighted_root (b : Index) :
    root β γ a b = coefficient (β 0) (γ 0) (γ 1) a b * readZ (β 1) b := by
  rw [coefficient,root]
  ring

/-- Diagonal part under the last mixer. -/
theorem root_one :
    pairSum (root β γ a) one = (Real.cos (2*β 1) : ℂ) * endpoint β γ a z := by
  rw [pairSum,endpoint,dress,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [weighted_root,readZ]
  rcases classify b with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [same_one,y,x_same];ring
  · rw [opposite_one,z,opposite_one];ring

/-- Off-diagonal part under the last mixer. -/
theorem root_x :
    pairSum (root β γ a) x = (Real.sin (2*β 1) : ℂ) * endpoint β γ a y := by
  rw [pairSum,endpoint,dress,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [weighted_root,readZ]
  rcases classify b with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [x_same,y,x_same];ring
  · rw [x_opposite,z,opposite_one];ring

/-- A second diagonal sign cancels the first sign. -/
theorem root_z :
    pairSum (root β γ a) z = (Real.cos (2*β 1) : ℂ) * endpoint β γ a one := by
  rw [pairSum,endpoint,dress,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [weighted_root,readZ]
  rcases classify b with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [y,x_same,z,same_one]
    cases i <;> simp [Message.spin] <;> ring
  · rw [z,opposite_one];ring

/-- Two off-diagonal Y entries contribute the negative X term. -/
theorem root_y :
    pairSum (root β γ a) y = -(Real.sin (2*β 1) : ℂ) * endpoint β γ a x := by
  rw [pairSum,endpoint,dress,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [weighted_root,readZ]
  rcases classify b with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [y,x_same];ring
  · rw [x_opposite,z,opposite_one,zero_mul,mul_zero,zero_add]
    linear_combination coefficient (β 0) (γ 0) (γ 1) a (opposite i) *
      (Real.sin (2*β 1) : ℂ) * y_square i

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
