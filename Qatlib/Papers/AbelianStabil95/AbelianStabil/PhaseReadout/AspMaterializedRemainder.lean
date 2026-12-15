/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspColumnReduction
public import Qatlib.Concepts.Execution.Encoding.IntWordFraming.WordFraming.FourierRecovery

@[expose] public section

/-!
# Materialized remainder normalization

[Kitaev1995], Section 1. Tabulating every updated column makes
each coordinate read refer to one stored integer and lets each
active iteration evaluate the quotient once.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.IntWordFraming.WordFraming

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Tabulate a finite integer column into a vector. -/
@[noinline] def aspColumnTable {k : ℕ} (v : AspLattice k) : Vector ℤ k := Vector.ofFn v

/-- Read the stored column as a coordinate function. -/
def aspMaterializeColumn {k : ℕ} (v : AspLattice k) : AspLattice k :=
  let xs := aspColumnTable v
  fun i => xs[i.val]

/-- Tabulating a finite integer column preserves its coordinates. -/
theorem asp_materialize_column_eq {k : ℕ} (v : AspLattice k) : aspMaterializeColumn v = v := by
  funext i
  simp [aspMaterializeColumn, aspColumnTable]

/-- Normalize the first coordinates with a stored column at every update. -/
def aspReduceUpperMaterialized {k : ℕ} (B : Fin k → AspLattice k) :
    ℕ → AspLattice k → AspLattice k
  | 0, v => v
  | m+1, v => if h : m < k then
      let j : Fin k := ⟨m,h⟩
      let q := v j / B j j
      aspReduceUpperMaterialized B m (aspMaterializeColumn (v - q • B j))
    else aspReduceUpperMaterialized B m v

/-- Materialization does not change the recursion's value. -/
theorem asp_reduce_upper_materialized_eq {k : ℕ} (B : Fin k → AspLattice k) (m : ℕ)
    (v : AspLattice k) : aspReduceUpperMaterialized B m v = aspReduceUpper B m v := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < k <;>
      simp [aspReduceUpperMaterialized, aspReduceUpper, h, asp_materialize_column_eq, ih]

/-- Normalize every column and store the completed canonical family. -/
def aspMaterializedNormalization {k : ℕ} (B : Fin k → AspLattice k) :
    Fin k → AspLattice k :=
  materializeMatrix (fun j => aspReduceUpperMaterialized B j.val (B j))

/-- The materialized family has the same coordinates as descending
remainder reduction and consequently the same correctness invariants. -/
theorem asp_materialized_normalization_eq {k : ℕ} (B : Fin k → AspLattice k) :
    aspMaterializedNormalization B = fun j => aspReduceUpper B j.val (B j) := by
  let T : Matrix (Fin k) (Fin k) ℤ := fun j => aspReduceUpperMaterialized B j.val (B j)
  change materializeMatrix T = _
  calc
    _ = T := materializeMatrix_eq T
    _ = _ := by
      funext j
      exact asp_reduce_upper_materialized_eq B j.val (B j)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
