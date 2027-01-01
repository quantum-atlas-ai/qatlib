/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinTable
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinParameters
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Highly symmetric Latin squares at arbitrarily large orders

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

/-- Addition modulo n+2 makes a commutative Latin table. -/
def cyclic (n : ℕ) : Table (Fin (n+2)) where
  entry := (· + ·)
  row := fun a c => c - a
  col := fun b c => c - b
  read_row := add_sub_cancel
  read_col := fun b c => sub_add_cancel c b
  find_row := add_sub_cancel_left
  find_col := add_sub_cancel_right

/-- The cyclic square has the same strongly regular parameters as
any Latin square of that order. -/
theorem cyclic_srg (n : ℕ) :
    (graph (board (cyclic n))).IsSRGWith ((n+2)^2) (3*(n+2-1)) (n+2) 6 := by
  have h := parameters (board (cyclic n)) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h
  exact h

/-- Transposing rows and columns preserves the symbol. -/
def transposeCell (n : ℕ) (x : Cell (board (cyclic n))) : Cell (board (cyclic n)) := by
  refine ⟨![x.val 1,x.val 0,x.val 2],?_⟩
  change x.val 2 = x.val 1 + x.val 0
  exact (show x.val 2 = x.val 0 + x.val 1 from x.property).trans (add_comm _ _)

/-- Transposition is its own inverse. -/
theorem transpose_twice (n : ℕ) (x : Cell (board (cyclic n))) :
    transposeCell n (transposeCell n x) = x :=
  Subtype.ext (triple_ext rfl rfl rfl)

/-- Transposition sends edges to edges. -/
theorem transpose_edge {n : ℕ} {x y : Cell (board (cyclic n))}
    (h : (graph (board (cyclic n))).Adj x y) :
    (graph (board (cyclic n))).Adj (transposeCell n x) (transposeCell n y) := by
  refine ⟨fun e => h.1 ((transpose_twice n x).symm.trans
    ((congrArg (transposeCell n) e).trans (transpose_twice n y))),?_⟩
  obtain ⟨i,hi⟩ := h.2
  fin_cases i
  · exact ⟨1,hi⟩
  · exact ⟨0,hi⟩
  · exact ⟨2,hi⟩

/-- A nontrivial automorphism of every member of the cyclic family. -/
def transposeGraph (n : ℕ) : graph (board (cyclic n)) ≃g graph (board (cyclic n)) where
  toFun := transposeCell n
  invFun := transposeCell n
  left_inv := transpose_twice n
  right_inv := transpose_twice n
  map_rel_iff' := by
    intro x y
    change (graph (board (cyclic n))).Adj (transposeCell n x) (transposeCell n y) ↔ _
    exact ⟨fun h => by simpa only [transpose_twice] using transpose_edge h,transpose_edge⟩

/-- Large order alone does not imply asymmetry. The cyclic table
contains the two distinct cells (0,1,1) and (1,0,1). -/
theorem cyclic_not_rigid (n : ℕ) : ¬ Rigid (board (cyclic n)) := by
  intro h
  let u : Fin (n+2) := ⟨0,by omega⟩
  let v : Fin (n+2) := ⟨1,by omega⟩
  let x : Cell (board (cyclic n)) := ⟨atCell (cyclic n) u v,rfl⟩
  have he : v = u := congrArg (fun z : Cell (board (cyclic n)) => z.val 0)
    (h (transposeGraph n) x)
  exact Nat.one_ne_zero (congrArg Fin.val he)

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
