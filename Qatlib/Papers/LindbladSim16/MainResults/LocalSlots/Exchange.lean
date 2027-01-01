/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalSlots.Ports
public import Qatlib.Papers.LindbladSim16.MainResults.LocalSlots.Shade

@[expose] public section

/-!
# A local involution from four position lookups
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalSlots

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots Sparse)
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {D d n m q b : ℕ} {A : Operator D} {M : ℝ}

open scoped Classical

/-- The padded position equals the input line when no slot is
present. A separate flag distinguishes padding from a diagonal hit. -/
def atLine (u : Fin D → Option (Fin D)) (i : Fin D) := (u i).getD i

variable (U : Ports D) (e : Fin D ≃ Reg n) (c : Shade n)

/-- Match only mutually consistent row and column replies. -/
def Edge (i j : Fin D) :=
  U.row i = some j ∧ U.col j = some i ∧ Matches c (e i) (e j)

def Front (i : Fin D) := Edge U e c i (atLine U.row i)

def Back (j : Fin D) := Edge U e c (atLine U.col j) j

/-- Check the proposed row candidate by a reverse lookup and the
column candidate by a forward lookup. Unpaired positions are fixed. -/
def exchange (i : Fin D) :=
  if Front U e c i then atLine U.row i
  else if Back U e c i then atLine U.col i else i

variable {U e c} {i j : Fin D}

theorem Edge.front (h : Edge U e c i j) : Front U e c i := by
  rw [Front,atLine,h.1,Option.getD_some]
  exact h

theorem Edge.back (h : Edge U e c i j) : Back U e c j := by
  rw [Back,atLine,h.2.1,Option.getD_some]
  exact h

theorem Edge.forward (h : Edge U e c i j) : exchange U e c i = j := by
  rw [exchange,ite_eq_left h.front,atLine,h.1,Option.getD_some]

theorem Edge.reverse (h : Edge U e c i j) : exchange U e c j = i := by
  by_cases he : Front U e c j
  · have hu := disjoint h.2.2 he.2.2
    have hji := e.injective hu.1
    subst j
    exact h.forward
  · rw [exchange,ite_eq_right he,ite_eq_left h.back,atLine,h.2.1,Option.getD_some]

theorem involutive (U : Ports D) (e : Fin D ≃ Reg n) (c : Shade n) :
    Function.Involutive (exchange U e c) := by
  intro i
  by_cases h : Front U e c i
  · exact (congrArg (exchange U e c) (Edge.forward h)).trans (Edge.reverse h)
  by_cases k : Back U e c i
  · exact (congrArg (exchange U e c) (Edge.reverse k)).trans (Edge.forward k)
  simp only [exchange,h,k,ite_false]

/-- No arbitrary completion procedure appears in this permutation. -/
def permutation (U : Ports D) (e : Fin D ≃ Reg n) (c : Shade n) :=
  (involutive U e c).toPerm

end Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
