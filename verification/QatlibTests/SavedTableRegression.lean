/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section


/-!
# Regression Checks for the Saved Table Arithmetic Interface

Exercises the saved-table finite-precision interface: tabulation and value collection finish to the expected entries, event and tail-packet masses total correctly, and structural index bookkeeping matches the plain computation on concrete tables.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace QatlibTests.SavedTableRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable
open scoped BigOperators

-- Exactly the scalar type of Frozen's GaussianRational alias, without importing
-- the unrelated SDP and trace-norm development just to test table construction.
private abbrev GaussianRational := QuadraticAlgebra ℚ (-1) 0

-- Literal complete contract: independent value-only child code, exact input
-- indices, inherited scalar observations and selected traversal counts.
example {α : Type} {n : ℕ} (indices : List (Fin n))
    (hi : indices = List.finRange n) (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (g : Fin n → α) (hg : ∀ i, (f i).arithmetic.value = g i) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing indices hi f).arithmetic.value = Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Value.tabulate indices hi g ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing indices hi f).arithmetic.work = ∑ i : Fin n, (f i).arithmetic.work ∧
      (∀ e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event, (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing indices hi f).counts e =
        (∑ i : Fin n, (f i).counts e) + Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost n e) := by
  refine ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing_refines_value indices hi f g hg, ?_,
    fun e => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing_counts indices hi f e⟩
  rw [Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing_arithmetic_eq, Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Structural.tabulate_work]

-- Repeated equal results and equal charges must not be deduplicated.
private def repeated (_ : Fin 3) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ :=
  ⟨⟨7, 5, 2⟩, fun e => if e = .child then 2 else 0⟩

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing (List.finRange 3) rfl repeated).arithmetic.value.toList = [7,7,7] := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing (List.finRange 3) rfl repeated).arithmetic.work = 15 := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing (List.finRange 3) rfl repeated).arithmetic.cells = 6 := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing (List.finRange 3) rfl repeated).counts .child = 9 := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing (List.finRange 3) rfl repeated).counts .check = 20 := by
  decide +kernel
example : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Value.tabulate (List.finRange 3) rfl (fun _ : Fin 3 => (7 : ℕ)) =
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing (List.finRange 3) rfl repeated).arithmetic.value := by
  symm
  exact Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing_refines_value _ rfl repeated _ (fun _ => rfl)

-- Empty production still performs closed-end checks and one capacity request;
-- no scalar child may be called, and no output slot or push is requested.
private def emptyChild (i : Fin 0) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ := Fin.elim0 i
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing [] rfl emptyChild).arithmetic.value.toList = [] := rfl
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing [] rfl emptyChild).counts .check = 5 := rfl
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing [] rfl emptyChild).counts .reserve = 1 := rfl
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing [] rfl emptyChild).counts .child = 0 := rfl
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing [] rfl emptyChild).counts .push = 0 := rfl
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing [] rfl emptyChild).counts .slot = 0 := rfl

-- A genuine non-real Gaussian-rational table preserves imaginary signs.
-- Child arithmetic is independent of the table collector's event accounting.
private def scalar (i j : Fin 2) : GaussianRational :=
  ⟨if i = j then 1 else 0, (i.val : ℚ) - (j.val : ℚ)⟩
private def matrixChild (i j : Fin 2) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed GaussianRational :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift ⟨scalar i j, 3, 1⟩
private def matrixView (v : Vector (Vector GaussianRational 2) 2) :
    List (List (ℚ × ℚ)) :=
  v.toList.map (fun row => row.toList.map (fun z => (z.re,z.im)))

example : matrixView (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tableUsing (List.finRange 2) rfl matrixChild).arithmetic.value =
    [[(1,0),(0,-1)],[(0,1),(1,0)]] := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tableUsing (List.finRange 2) rfl matrixChild).arithmetic.work = 12 := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tableUsing (List.finRange 2) rfl matrixChild).arithmetic.cells = 4 := by
  decide +kernel
example : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tableUsing (List.finRange 2) rfl matrixChild).counts = 102 := by
  decide +kernel
-- Six requested slots count rows plus entries, not peak live bytes or memory.
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tableUsing (List.finRange 2) rfl matrixChild).counts .slot = 6 := by
  decide +kernel

-- The collector preserves a pre-existing accumulator and repeated payloads.
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect [4,4,2] #[9,8]).value = #[9,8,4,4,2] := rfl
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect [4,4,2] #[9,8]).calls = 4 := rfl
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect [4,4,2] #[9,8]).pushes = 3 := rfl
example : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Value.collect [4,4,2] #[9,8] = (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect [4,4,2] #[9,8]).value :=
  (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect_value_eq_plain _ _).symm

example (n : ℕ) (p : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.TailPacket GaussianRational n) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish p).value = Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Value.finish p ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish p).calls = n+2 ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish p).pushes = n+1 :=
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish_value_eq_plain p, (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish_spec p).2⟩

-- Real suffix reductions include all inherited equal ledger values.
example {α : Type} {n : ℕ} (f : Fin n → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) (C : ℕ)
    (hc : ∀ i, (f i).arithmetic.cells ≤ (f i).arithmetic.work ∧
      (f i).arithmetic.work ≤ C)
    (suffix : List (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α))
    (hs : ∃ pre, pre ++ suffix = (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate f (List.finRange n)).runs) :
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.work) suffix).value ≤ n*C ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.work) suffix).value.size ≤ (n*C).size) ∧
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.cells) suffix).value ≤ n*C ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField (fun q => q.cells) suffix).value.size ≤ (n*C).size) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulate_ledger_suffix_bound f C hc suffix hs

#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing_refines_value
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tableUsing_counts
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish_value_eq_plain
end QatlibTests.SavedTableRegression
