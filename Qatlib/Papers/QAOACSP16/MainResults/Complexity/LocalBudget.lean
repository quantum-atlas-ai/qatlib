/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.BooleanRun

@[expose] public section

/-!
# Resources of the realized-table algorithm

The numerator arrays are built once per support row. Every
recorded string is scored by one pass through the m tables,
followed by a comparison with the current best integer count.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Table

open PredicateFour.CSPFamily Trial
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V : Type} [Fintype V] [DecidableEq V] {m k r : ℕ}
variable (H : Fin m → Finset V) (q : Tables H)

/-- Total number of elementary gates in the repeated experiments
as obtained from the actual compiled words. -/
def compiledSize (k r : ℕ) (β γ : ℝ) :=
  ∑ t : Fin (2^k), ∑ _i : Fin r, GateCount (compile H q t β γ)

omit [Fintype V] [DecidableEq V] in
/-- A hit counter never exceeds the number of input tables. -/
theorem hit_bound (x : V → Bool) : hits H q x ≤ m := by
  have hi (i : Fin m) :
      (if q i (address (H i) x) then 1 else 0 : ℕ) ≤ 1 := by split <;> simp
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans_eq (by simp)

/-- The number of table reads for hit counts plus the one-time
numerator scans, counting one read at a local address. -/
def tableReads (hr : 0 < r) (y : Fin (2^k) → Fin r → V → Bool) :=
  2^k * reads H + ((tournament H q (by positivity) hr y).2.2 + 1) * m

omit [Fintype V] in
/-- Linear dependence on m at fixed arity and shot budget. -/
theorem table_bound (hw : ∀ i, (H i).card ≤ k) (hr : 0 < r)
    (y : Fin (2^k) → Fin r → V → Bool) :
    tableReads H q hr y ≤ m * 4^k + 2^k*r*m := by
  rw [tableReads,(tournament_spec H q (by positivity) hr y).1]
  exact Nat.add_le_add_right (reads_le H hw) _

variable {P : Type} [Fintype P] [DecidableEq P] {F : CSPFamily V P}
variable {Q : ∀ i, P → (F.scope i → Bool) → Bool}

/-- The compiled word count applies to every measured instance
without gaining any dependence on the unknown input distribution. -/
theorem compiled_bound (hn : ∀ i, (F.scope i).Nonempty) (he : Trial.implements F (read F Q))
    (hw : F.BoundedArity k) (ω : Fin F.m → P) (β γ : ℝ) :
    compiledSize F.scope (fun i => Q i (ω i)) k r β γ ≤
      2^k*r*(2*Fintype.card V + F.m*(2*k-1)) := by
  unfold compiledSize
  simp_rw [compile_eq hn he ω]
  exact Rows.gate_bound hn ω β γ hw

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Table
