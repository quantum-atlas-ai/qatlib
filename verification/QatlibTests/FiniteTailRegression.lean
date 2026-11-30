/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Semantics
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section


/-!
# Regression Checks for the Finite Tail Program Driver

The complete driver contract of the finite-tail program is consumed with only primitive refinement equations supplied: the metered and plain drivers agree, decoded stages equal the level sums on non-commuting Gaussian-rational tables, and no expected table or certificate is fed to either program.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace QatlibTests.FiniteTailRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram
open scoped BigOperators

-- The complete driver contract consumes only primitive refinement equations.
-- No expected final table, correct intermediate transcript, inverse or PSD
-- certificate is supplied to either executable program.
example {α : Type} [Semiring α] [Star α] {k r : ℕ}
    (M : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.ObservedKernel α) (h : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Refines (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel α) M)
    (v : Vector α r) (A : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table α r) k) (D : ℕ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Metered.driver M v A D).arithmetic.value = Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel α) v A D ∧
    (∀ s : Fin (D+1), Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.decode ((Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel α) v A D)[s]) =
      ∑ t ∈ Finset.Ico (s : ℕ) D, Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.level A v t) ∧
    (∀ s : Fin (D+1), Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.decode ((Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Metered.driver M v A D).arithmetic.value[s]) =
      ∑ t ∈ Finset.Ico (s : ℕ) D, Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.level A v t) :=
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.driver_refines _ _ h _ _ _, Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.driver_decode v A D,
    Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.observed_driver_decode M h v A D⟩

-- The exact same Gaussian-rational scalar type used by Frozen, with a narrow
-- import rather than the unrelated SDP development.
private abbrev G := QuadraticAlgebra ℚ (-1) 0
private def v : Vector G 2 := ⟨#[1, ⟨0,1⟩], rfl⟩
private def A0 : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table G 2 := ⟨#[⟨#[1, ⟨0,1⟩],rfl⟩, ⟨#[0,0],rfl⟩],rfl⟩
private def A1 : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table G 2 := ⟨#[⟨#[0,0],rfl⟩, ⟨#[1,1],rfl⟩],rfl⟩
private def A : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table G 2) 2 := ⟨#[A0,A1],rfl⟩
private def view {n r : ℕ} (out : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table G r) n) :
    List (List (List (ℚ × ℚ))) :=
  out.toList.map (fun t => t.toList.map (fun row => row.toList.map (fun z => (z.re,z.im))))

example : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.decode A0 * Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.decode A1 ≠ Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.decode A1 * Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.decode A0 := by
  decide +kernel

-- A0 and A1 do not commute. The imaginary off-diagonal entries and all suffix
-- tables are independently fixed, so missing conjugation or reversed factors
-- cannot pass by merely checking the length or final zero entry.
example : view (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel G) v A 3) =
    [[[(3,0),(0,-1)],[(0,1),(5,0)]],
     [[(2,0),(0,0)],[(0,0),(4,0)]],
     [[(2,0),(0,0)],[(0,0),(2,0)]],
     [[(0,0),(0,0)],[(0,0),(0,0)]]] := by
  decide +kernel

-- These are declared demonstration scalar source tariffs, not rational-bit or
-- host-machine costs. Both values and the inherited work come from the same
-- executed callbacks and cached matrix stages.
private def stamp (x : G) (work : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed G :=
  ⟨⟨x,work,0⟩, fun e => if e = .child then 1 else 0⟩
private def measured : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.ObservedKernel G where
  zero := 0
  add x y := stamp (x+y) 2
  mul x y := stamp (x*y) 3
  conj x := stamp (star x) 1
/-- The exact `measured_refines` invariant under the original hypotheses and resource conventions. -/
private theorem measured_refines : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Refines (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel G) measured :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Metered.driver measured v A 3).arithmetic.value =
    Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel G) v A 3 := Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.driver_refines _ _ measured_refines _ _ _
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Metered.driver measured v A 3).arithmetic.work = 574 := by
  decide +kernel

private def wrongConjugation : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Kernel G := { Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel G with conj := id }
example : view (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver wrongConjugation v A 3) ≠
    view (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel G) v A 3) := by
  decide +kernel

example : view (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel G) v A 0) =
    [[[(0,0),(0,0)],[(0,0),(0,0)]]] := by
  decide +kernel

private def noLetters : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table G 2) 0 := ⟨#[],rfl⟩
example : view (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel G) v noLetters 2) =
    [[[(1,0),(0,-1)],[(0,1),(1,0)]],
     [[(0,0),(0,0)],[(0,0),(0,0)]],
     [[(0,0),(0,0)],[(0,0),(0,0)]]] := by
  decide +kernel

private def noCoordinates : Vector G 0 := ⟨#[],rfl⟩
private def emptyMatrix : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table G 0 := ⟨#[],rfl⟩
private def emptyMatrices : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table G 0) 2 := ⟨#[emptyMatrix,emptyMatrix],rfl⟩
example : view (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel G) noCoordinates emptyMatrices 3) =
    [[],[],[],[]] := by decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Metered.driver measured noCoordinates emptyMatrices 3).arithmetic.work = 0 := by
  decide +kernel
example : 0 < (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Metered.driver measured noCoordinates emptyMatrices 3).counts .check := by
  decide +kernel

-- Repeated equal letters are two transfer terms, not a deduplicated set.
private def oneVector : Vector G 1 := ⟨#[1],rfl⟩
private def oneMatrix : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table G 1 := ⟨#[⟨#[1],rfl⟩],rfl⟩
private def repeatedLetters : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table G 1) 2 := ⟨#[oneMatrix,oneMatrix],rfl⟩
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.algebraKernel G) oneVector repeatedLetters 2)[0][0][0] = 3 := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Metered.driver measured oneVector repeatedLetters 2).arithmetic.work = 58 := by
  decide +kernel

#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.driver_refines
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.driver_decode
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.observed_driver_decode
end QatlibTests.FiniteTailRegression
