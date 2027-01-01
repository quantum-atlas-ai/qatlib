/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SidePorts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Returning a signed bipartite permutation to system orientation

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

/-- Toggle the leading bit only. -/
def switch (i : Fin (2*D)) := address (1 - side i) (base i)

theorem switch_address (a : Fin 2) (i : Fin D) :
    switch (address a i) = address (1 - a) i := by
  rw [switch,side_address,base_address]

theorem twice (D : ℕ) : Function.Involutive (switch (D:=D)) := by
  intro i
  obtain ⟨a,x,rfl⟩ := address_surjective i
  rw [switch_address,switch_address,sub_sub_cancel]

/-- The permutation acts on columns when multiplied on the right. -/
theorem switch_column (V : Operator (2*D)) (i j : Fin (2*D)) :
    (V * permMatrix (switch (D:=D))) i j = V i (switch j) := by
  simp [Matrix.mul_apply,permMatrix]

/-- A sign-plane word followed on its input side by the common bit flip. -/
def word (v : Fin D ≃ Reg n) (U : Ports D) (P : Plane D) (r : Bool) : Operator (2*D) :=
  (paint P).word (links U) (wires v) (color n) r * permMatrix (switch (D:=D))

/-- Each completed word is an actual one-sparse unitary on the doubled space. -/
theorem legal (v : Fin D ≃ Reg n) (U : Ports D) (P : Plane D) (r : Bool) :
    word v U P r ∈ Matrix.unitaryGroup _ ℂ ∧ Sparse 1 (word v U P r) := by
  let e := (permutation (links U) (wires v) (color n)).trans (twice D).toPerm
  let p (i : Fin (2*D)) := sign ((paint P).flag (links U) (wires v) (color n) r i)
  have he : word v U P r = SparseLists.matrix e p := by
    ext i j
    rw [word,switch_column]
    have ht (x : Fin (2*D)) : x = switch j ↔ switch x = j := by
      constructor
      · rintro rfl
        exact twice D _
      · intro h
        rw [←h,twice D _]
    simp only [Plane.word,SparseLists.matrix,Matrix.of_apply,ht,e,Equiv.trans_apply,p]
    rfl
  rw [he]
  exact ⟨matrix_unitary e p (fun i => by
    unfold p
    simp only [Native.sign]
    split <;> norm_num),matrix_sparse e p⟩

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
