/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Pair

@[expose] public section

/-!
# One-bond moments for two-layer contraction

Summing a paired phase against a single-site Pauli entry gives
four elementary transfer identities.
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

/-- Uniform input expectation with one external bond attached. -/
def transfer (t : ℝ) (F : Index → ℂ) (a : Index) :=
  (1/2 : ℂ) * ∑ b, factor t a b * F b

/-- Weight after tracing an entire terminal vertex. -/
def overlap (t : ℝ) (a : Index) := one a + (Real.cos t : ℂ) * x a

variable (t : ℝ) (u : Bool)

/-- The overlap is one when the parent index is diagonal. -/
theorem overlap_same : overlap t (same u) = 1 := by simp [overlap,one,x]

/-- The off-diagonal overlap is the cosine of the first cost angle. -/
theorem overlap_opposite : overlap t (opposite u) = Real.cos t := by
  cases u <;> simp [overlap,one,x]

/-- Each index is either diagonal or off diagonal. -/
theorem classify (a : Index) : (∃ i, a = same i) ∨ (∃ i, a = opposite i) := by
  rcases a with ⟨_|_,_|_⟩ <;> decide

/-- Phase against a diagonal child. -/
theorem phase_diagonal (a : Index) (j : Bool) :
    factor t a (same j) = overlap t a + Real.sin t * y a * spin j := by
  rcases classify a with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [overlap_same,show factor t (same i) (same j) = 1 from phase_same _ _ _]
    simp [y,x]
  · rw [overlap_opposite,show factor t (opposite i) (same j) = _
      from phase_left t i j]
    have hx : x (opposite i) = 1 := by cases i <;> simp [x]
    rw [y,hx,mul_one]
    change _ = _ + _ * (Complex.I * spin i) * _
    ring

/-- Phase against an off-diagonal child. -/
theorem phase_cross (a : Index) (j : Bool) :
    factor t a (opposite j) = (Real.cos t : ℂ) * one a + x a +
      Real.sin t * z a * I * spin j := by
  rcases classify a with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [show factor t (same i) (opposite j) = _ from phase_right t i j]
    simp only [z,one,x,ite_true,one_mul,mul_one,add_zero]
    ring
  · rw [show factor t (opposite i) (opposite j) = 1 from phase_double _ _ _]
    cases i <;> simp [z,x,one]

/-- Identity through one cost bond. -/
theorem transfer_one (a : Index) : transfer t one a = overlap t a := by
  rw [transfer,sum_index]
  simp only [phase_diagonal,phase_cross,Fintype.sum_bool]
  simp [one,Message.spin]
  ring

/-- Pauli X through one cost bond. -/
theorem transfer_x (a : Index) :
    transfer t x a = (Real.cos t : ℂ) * one a + x a := by
  rw [transfer,sum_index]
  simp only [phase_diagonal,phase_cross,Fintype.sum_bool]
  simp [x,Message.spin]
  ring

/-- Pauli Z through one cost bond. -/
theorem transfer_z (a : Index) : transfer t z a = (Real.sin t : ℂ) * y a := by
  rw [transfer,sum_index]
  simp only [phase_diagonal,phase_cross,Fintype.sum_bool]
  simp [z,one,Message.spin]
  ring

/-- Pauli Y through one cost bond. -/
theorem transfer_y (a : Index) : transfer t y a = -(Real.sin t : ℂ) * z a := by
  rw [transfer,sum_index]
  simp only [phase_diagonal,phase_cross,Fintype.sum_bool]
  simp [y,x,Message.spin]
  ring_nf
  rw [Complex.I_sq]
  ring

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
