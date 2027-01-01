/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideCode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reciprocal queries with opposite flag bits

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

/-- Refer to the opposite sector only on a valid answer. -/
def link (u : Fin D → Option (Fin D)) (i : Fin (2*D)) :=
  (u (base i)).map (address (1 - side i))

/-- Row and column lookups use precisely the old slot numbers. -/
def links (U : Ports D) : Ports (2*D) := ⟨link U.row,link U.col⟩

/-- The same plane value is used for a system index, independently of either flag. -/
def paint (P : Plane D) : Plane (2*D) where
  enabled i j := P.enabled (base i) (base j)
  minus i j := P.minus (base i) (base j)

theorem valid (u : Fin D → Option (Fin D)) (i : Fin (2*D)) :
    (link u i).isSome = (u (base i)).isSome := by simp [link]

theorem position (u : Fin D → Option (Fin D)) (i : Fin (2*D)) :
    base (atLine (link u) i) = atLine u (base i) := by
  cases h : u (base i) <;> simp [atLine,link,h,base_address]

/-- The extra reply wire is the XOR of the addressing flag with the validity bit. -/
theorem position_flag (v : Fin D ≃ Reg n) (u : Fin D → Option (Fin D)) (i : Fin (2*D)) :
    wires v (atLine (link u) i) 0 = (wires v i 0 ^^ (u (base i)).isSome) := by
  obtain ⟨a,j,rfl⟩ := address_surjective i
  fin_cases a <;> cases h : u j <;>
    simp [lead,link,atLine,side_address,base_address,h]

theorem present (u : Fin D → Option (Fin D)) (a : Fin 2) (i j : Fin D) :
    link u (address a i) = some (address (1-a) j) ↔ u i = some j := by
  cases h : u i <;> simp [link,h,side_address,base_address,address_eq]

/-- The sole orientation picks exactly the edges from flag zero to flag one,
with mutual row and column checks on the original data. -/
theorem oriented (U : Ports D) (v : Fin D ≃ Reg n) (a c : Fin 2) (i j : Fin D) :
    Edge (links U) (wires v) (color n) (address a i) (address c j) ↔
      (a = 0 ∧ c = 1) ∧ U.row i = some j ∧ U.col j = some i := by
  rw [Edge,color_iff]
  have hr := present U.row 0 i j
  have hc := present U.col 1 j i
  norm_num at hr hc
  by_cases h : a = 0 ∧ c = 1
  · rcases h with ⟨rfl,rfl⟩
    simp [links,hr,hc]
  · simp [h]

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
