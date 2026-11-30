/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.NormalizedLikelihood
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Regression Checks for Normalizing Raw Likelihood Data

Regression fixtures where supplied candidate columns do not sum to one: the pipeline charges both column normalizations, rejects zero and empty columns instead of fabricating normalized laws, and end-to-end decoder and exponential-risk consumers run on genuinely unnormalized raw data.
-/
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.NormalizedLikelihood

set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.NormalizedLikelihoodRegression

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open FiniteSelection RationalNormalization NormalizedLikelihood
open FiniteRationalLikelihood FiniteInformationDivergence

/-- Raw data are not assumed to sum to one. -/
def single : Vector ℚ 2 := Vector.ofFn fun i : Fin 2 => if i = 0 then 2 else 1

/-- Both supplied candidate columns have total four, rather than one. -/
def raw : Vector (Vector ℚ 2) 2 :=
  Vector.ofFn fun j : Fin 2 => Vector.ofFn fun i : Fin 2 => if j = i then 1 else 3

/-- The same bit run materializes the exact normalized weights and its fee. -/
theorem single_normalization :
    (normalize single).map (fun r => (r.values.toList, r.gates)) =
      some ([2 / 3, 1 / 3], 593) := by
  decide +kernel

/-- The full family pays both column normalizations, including the column that
is ultimately not selected. -/
theorem all_columns_receipt :
    (normalizeFamily raw).map (fun r =>
      (r.toList.map (fun col => col.values.toList), normalizationCharge r)) =
      some ([[1 / 4, 3 / 4], [3 / 4, 1 / 4]], 1600) := by
  decide +kernel

/-- Actual output and combined work include 1600 table-production gates in
addition to the same 3634/6452 gate likelihood scans. -/
theorem composed_receipts :
    (run raw (fun _ : Fin 2 => 0)).map
      (fun out => (out.1.candidate, out.1.gates, out.2)) = some (1, 3634, 5234) ∧
    (run raw (fun _ : Fin 2 => 1)).map
      (fun out => (out.1.candidate, out.1.gates, out.2)) = some (0, 6452, 8052) ∧
    (run raw (Fin.elim0 : Fin 0 → Fin 2)).map
      (fun out => (out.1.candidate, out.1.gates, out.2)) = some (0, 74, 1674) := by
  decide +kernel

/-- A zero column is rejected; it is not replaced by a fabricated normalized
law and is not silently skipped in the candidate family. -/
theorem zero_column_rejected :
    (normalize (Vector.ofFn (fun _ : Fin 2 => (0 : ℚ)))).isNone = true ∧
    (run (Vector.ofFn (fun j : Fin 2 =>
      Vector.ofFn (fun _ : Fin 2 => if j = 0 then (0 : ℚ) else 1)))
      (fun _ : Fin 1 => 0)).isNone = true := by
  decide +kernel

/-- An empty column has zero total and fails, while a family with no columns
vacuously succeeds; the actual decoder always has c+1 candidates. -/
theorem empty_cases :
    (normalize (Vector.ofFn (Fin.elim0 : Fin 0 → ℚ))).isNone = true ∧
    (normalizeFamily (Vector.ofFn (Fin.elim0 : Fin 0 → Vector ℚ 2))).isSome = true := by
  decide +kernel

section Certified
open scoped Classical

/-- A genuine normalized law for the small-error producer regression. -/
noncomputable def actual : FinDist (Fin 2) where
  prob i := if i = 0 then 2 / 3 else 1 / 3
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

/-- This raw approximation totals nine tenths, so the endpoint must really
normalize it rather than assuming a probability table was supplied. -/
def approximate : Vector ℚ 2 := Vector.ofFn fun i : Fin 2 => if i = 0 then 3 / 5 else 3 / 10

/-- The raw finite approximation has a real pointwise certificate satisfying
m*eps<1, and the actual producer supplies the probability-law proofs. -/
theorem certified_small_error :
    ∃ (r : Result 2) (_hr : normalize approximate = some r)
      (hn : ∀ i : Fin 2, 0 ≤ r.values[i.val]) (hs : ∑ i : Fin 2, r.values[i.val] = 1),
      tv actual (distribution (fun i : Fin 2 => r.values[i.val]) hn hs) ≤ 2 / 15 := by
  have ha (i : Fin 2) : 0 ≤ approximate[i.val] := by
    fin_cases i <;> norm_num [approximate]
  have he (i : Fin 2) : |(approximate[i.val] : ℝ) - actual.prob i| ≤ 1 / 15 := by
    fin_cases i <;> norm_num [approximate, actual]
  have hb (i : Fin 2) : width approximate[i.val] ≤ 4 := by
    fin_cases i <;> decide +kernel
  obtain ⟨r, hr, hn, hs, ht, _, _⟩ := RationalTableProducer.produce approximate ha actual (1 / 15)
    he (by norm_num) 4 hb
  norm_num only at ht
  exact ⟨r, hr, hn, hs, ht⟩

/-- Literal end-to-end consumer starts with unnormalized finite raw data and
pointwise original-law errors, then binds the actual Option-valued program's
returned candidate and combined normalization/selection work. -/
theorem raw_pipeline_literal {c m n : ℕ} (a : Vector (Vector ℚ m) (c + 1))
    (ha : ∀ j : Fin (c + 1), ∀ i : Fin m, 0 ≤ a[j.val][i.val])
    (p : Fin (c + 1) → FinDist (Fin m)) (eps : ℝ)
    (herr : ∀ j : Fin (c + 1), ∀ i : Fin m,
      |(a[j.val][i.val] : ℝ) - (p j).prob i| ≤ eps)
    (hsmall : (m : ℝ) * eps < 1) (truth : Fin (c + 1)) (B : ℕ)
    (hB : ∀ j : Fin (c + 1), ∀ i : Fin m, width a[j.val][i.val] ≤ B) :
    ∃ (r : Vector (Result m) (c + 1)) (_hr : normalizeFamily a = some r)
      (hq : ∀ j i, 0 ≤ table r j i) (hsum : ∀ j, ∑ i, table r j i = 1),
      (p truth).probEvent (fun w : Fin n → Fin m =>
        (run a w).map (fun out => out.1.candidate) ≠ some truth) ≤
        (∑ j with j ≠ truth,
          (∑ i with (distribution (table r j) (hq j) (hsum j)).prob i ≠ 0,
            (distribution (table r truth) (hq truth) (hsum truth)).prob i) ^ n) +
          (n : ℝ) * ((m : ℝ) * eps) ∧
      ∀ (w : Fin n → Fin m) (out : Selection (Fin (c + 1)) × ℕ),
        run a w = some out → out.2 ≤ totalGateCap c m n B :=
  program_support_risk a ha p eps herr hsmall truth B hB

/-- Literal raw-to-normalizer-to-decoder exponential risk consumer. Positivity,
range and mean assumptions concern the explicit raw quotient formula; the
runtime still executes the bit normalizer and its combined gate ledger. -/
theorem raw_log_literal {c m n : ℕ} (a : Vector (Vector ℚ m) (c + 1))
    (ha : ∀ j : Fin (c + 1), ∀ i : Fin m, 0 < a[j.val][i.val])
    (p : Fin (c + 1) → FinDist (Fin m)) (eps : ℝ)
    (herr : ∀ j : Fin (c + 1), ∀ i : Fin m,
      |(a[j.val][i.val] : ℝ) - (p j).prob i| ≤ eps)
    (hsmall : (m : ℝ) * eps < 1) (truth : Fin (c + 1))
    (lo hi gap : Fin (c + 1) → ℝ) (hn : 0 < n)
    (hab : ∀ j, j ≠ truth → lo j < hi j) (hgap : ∀ j, j ≠ truth → 0 < gap j)
    (hrange : ∀ j, j ≠ truth → ∀ i,
      Real.log (referenceValue a j i : ℝ) - Real.log (referenceValue a truth i : ℝ) ∈
        Set.Icc (lo j) (hi j))
    (hmean : ∀ j, j ≠ truth →
      (∑ i : Fin m, (referenceValue a truth i : ℝ) *
        (Real.log (referenceValue a j i : ℝ) - Real.log (referenceValue a truth i : ℝ))) = -gap j)
    (B : ℕ) (hB : ∀ j : Fin (c + 1), ∀ i : Fin m, width a[j.val][i.val] ≤ B) :
    (p truth).probEvent (fun w : Fin n → Fin m =>
      (run a w).map (fun out => out.1.candidate) ≠ some truth) ≤
      (∑ j with j ≠ truth, Real.exp (-2 * (n : ℝ) * (gap j) ^ 2 / (hi j - lo j) ^ 2)) +
        (n : ℝ) * ((m : ℝ) * eps) ∧
    ∀ (w : Fin n → Fin m) (out : Selection (Fin (c + 1)) × ℕ),
      run a w = some out → out.2 ≤ totalGateCap c m n B :=
  program_log_risk a ha p eps herr hsmall truth lo hi gap hn hab hgap hrange hmean B hB

end Certified
end QatlibTests.NormalizedLikelihoodRegression
