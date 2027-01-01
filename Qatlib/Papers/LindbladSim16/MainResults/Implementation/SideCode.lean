/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagBlock
public import Qatlib.Papers.LindbladSim16.MainResults.LocalSlots.Plane
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating the two endpoints of every row-column edge by one flag bit

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open Qatlib.Papers.LindbladSim16.MainResults.Native (sign)
open Padding
variable {D n d b l m : ℕ} {A : Operator D} {γ : ℝ}


namespace TwoSides

/-- The system label below the leading bit. -/
def base (r : Fin (2*D)) := (finProdFinEquiv.symm r : Fin 2 × Fin D).2

/-- The first bit distinguishes the row end from the column end of a matched pair. -/
def side (r : Fin (2*D)) := (finProdFinEquiv.symm r : Fin 2 × Fin D).1

theorem base_address (a : Fin 2) (i : Fin D) : base (address a i) = i := by
  simp [base,address]

theorem side_address (a : Fin 2) (i : Fin D) : side (address a i) = a := by
  simp [side,address]

/-- Add one flag to the existing system code, using the original bit order. -/
def wires (v : Fin D ≃ Reg n) : Fin (2*D) ≃ Reg (n+1) where
  toFun r := Fin.cons (decide (side r = 1)) (v (base r))
  invFun x := address (if x 0 then 1 else 0) (v.symm (fun j => x j.succ))
  left_inv r := by
    obtain ⟨a,i,rfl⟩ := address_surjective r
    fin_cases a <;> simp [side_address,base_address]
  right_inv x := by
    funext i
    cases i using Fin.cases with
    | zero => cases he : x 0 <;> simp [he,side_address]
    | succ i => simp [base_address]

theorem lead (v : Fin D ≃ Reg n) (r : Fin (2*D)) :
    wires v r 0 = decide (side r = 1) := by simp [wires]

theorem body (v : Fin D ≃ Reg n) (r : Fin (2*D)) (i : Fin n) :
    wires v r i.succ = v (base r) i := by simp [wires]

/-- Every desired pair has the same first differing bit and orientation. -/
def color (n : ℕ) : Shade (n+1) := some (0,false)

theorem color_iff (v : Fin D ≃ Reg n) (a c : Fin 2) (i j : Fin D) :
    Matches (color n) (wires v (address a i)) (wires v (address c j)) ↔ a = 0 ∧ c = 1 := by
  fin_cases a <;> fin_cases c <;> simp [color,Matches,lead,side_address]

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
