/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveInfo.NeedleSearch

/-!
# Classical entry probes on distinct tables

The benchmark in [DurrHoyer1996], §1 p. 1, applies to values from an ordered
set. On this family a single equality query reconstructs the entire entry.
The reduction preserves the output and actual number of probes on each run.
-/

@[expose] public section

namespace Qatlib.Papers.QMinimum99

open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs

/-- The distinguished entry is zero. Other entries retain distinct positive labels. -/
def hiddenTable {N : ℕ} (z i : Fin N) : ℕ := if i = z then 0 else i.val + 1

/-- The hard family consists of injective tables whose unique minimum is the target. -/
theorem hidden_table_spec {N : ℕ} (z : Fin N) :
    Function.Injective (hiddenTable z) ∧ ∀ i, (∀ j, hiddenTable z i ≤ hiddenTable z j) ↔ i = z := by
  constructor
  · intro a b h
    by_cases ha : a = z <;> by_cases hb : b = z <;> simp_all [hiddenTable, Fin.ext_iff]
  · intro i
    constructor
    · intro h
      by_contra hi
      simpa [hiddenTable,hi] using h z
    · rintro rfl j
      simp [hiddenTable]

/-- Compile one full-value entry probe to one equality probe at the same address. -/
def toNeedle {N : ℕ} : QueryTree (Fin N) ℕ (Fin N) → QueryTree (Fin N) Bool (Fin N)
  | .leaf i => .leaf i
  | .ask i next => .ask i (fun b => toNeedle (next (if b then 0 else i.val+1)))

/-- The compilation preserves the returned index and the actual probe count together. -/
theorem to_needle_run {N : ℕ} (z : Fin N) (tree : QueryTree (Fin N) ℕ (Fin N)) :
    run (needleOracle z) (toNeedle tree) = run (hiddenTable z) tree := by
  induction tree with
  | leaf => rfl
  | ask i next ih =>
    by_cases hi : i = z <;> simp [toNeedle, run, needleOracle, hiddenTable, hi, ih]

/-- Half average success on the injective hidden-minimum family costs at least
N/2−1 probes for any finite randomization over adaptive full-value query trees. -/
theorem classical_minimum_lower {N : ℕ} (hN : 0 < N) {S : Type} [Fintype S]
    (weight : S → ℝ) (tree : S → QueryTree (Fin N) ℕ (Fin N)) (M : ℕ)
    (hw : ∀ s, 0 ≤ weight s) (hmass : ∑ s, weight s = 1)
    (hcost : ∀ s z, (run (hiddenTable z) (tree s)).2 ≤ M)
    (hsuccess : (1/2 : ℝ) ≤ ∑ s, weight s *
      (((Finset.univ.filter (fun z => (run (hiddenTable z) (tree s)).1 = z)).card : ℝ) / N)) :
    (N : ℝ)/2 - 1 ≤ M := by
  have hb := randomized_needle_success_upper weight (fun s => toNeedle (tree s)) M hw hmass
    (fun s z => (to_needle_run z (tree s)) ▸ hcost s z)
  simp only [needleSuccess, to_needle_run, Fintype.card_fin] at hb
  have h := (le_div_iff₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mp (hsuccess.trans hb)
  linarith

end Qatlib.Papers.QMinimum99
