/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TruncTaylor14.PrepareSelect.RoutedSelect

/-!
# Fixed-port Taylor SELECT consumer

Two different controlled terms have an order-sensitive effect, and changing the
second control bit removes just that term. The same word feeds the OAA ledger.
-/

set_option warningAsError true

open Qatlib.Papers.TruncTaylor14.PrepareSelectCount
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Papers.TruncTaylor14.PrepareSelect

/-- The two term matrices are a bit flip and the diagonal phase `diag(1,i)`. -/
private def terms (j : Fin 2) : Matrix Bool Bool ℂ :=
  if j = 0 then Matrix.of (fun x y => if x = y then 0 else 1)
  else Matrix.diagonal (fun x => if x then Complex.I else 1)

/-- The labels select the two different terms in order; the first bit is always active. -/
private def wires (b : Bool) : (Fin 2 → Bool) × TTIdx 2 2 :=
  (fun i => if i = 0 then true else b, id)

/-- The phase term on the right acts on the initial basis state first. -/
private theorem forward_entry :
    evaluate (selStep 2 2 Bool terms 0) (routedSelect 0 [0, 1])
      (true, wires true) (false, wires true) = 1 := by
  rw [routed_select_blocks, Matrix.blockDiagonal_apply_eq]
  simp [wires, terms, Matrix.mul_apply]

/-- Moving the phase term to the left gives a different output amplitude. -/
private theorem reversed_entry :
    evaluate (selStep 2 2 Bool terms 0) (routedSelect 0 [1, 0])
      (true, wires true) (false, wires true) = Complex.I := by
  rw [routed_select_blocks, Matrix.blockDiagonal_apply_eq]
  simp [wires, terms, Matrix.mul_apply]

example :
    evaluate (selStep 2 2 Bool terms 0) (routedSelect 0 [1, 0])
      (true, wires false) (false, wires false) = 1 := by
  rw [routed_select_blocks, Matrix.blockDiagonal_apply_eq]
  simp [wires, terms, Matrix.mul_apply]

example :
    evaluate (selStep 2 2 Bool terms 0) (routedSelect 0 [0, 1]) ≠
      evaluate (selStep 2 2 Bool terms 0) (routedSelect 0 [1, 0]) := by
  intro h
  have he := congrArg (fun M : Matrix (TTWs 2 2 Bool) (TTWs 2 2 Bool) ℂ =>
    M (true, wires true) (false, wires true)) h
  rw [forward_entry, reversed_entry] at he
  simpa using congrArg Complex.im he

example : taylorTerms terms 1 false false = -Complex.I := by
  simp [taylorTerms, terms]

example : adjointQueryCount (routedTaylorOAA (K := 2) (L := 2) (Sys := Bool) 0 1 1) = 6 ∧
    adjointGateCount (routedTaylorOAA (K := 2) (L := 2) (Sys := Bool) 0 1 1) = 21 :=
  (routed_taylor_oaa_semantics terms 0 1 1).2

#print axioms swap_positions_involutive
#print axioms route_select_step
#print axioms routed_select_semantics
#print axioms routed_select_well_formed
#print axioms routed_select_blocks
#print axioms routed_select_eq_public_select
#print axioms routed_taylor_oaa_semantics
#print axioms routed_taylor_oaa_unitary
