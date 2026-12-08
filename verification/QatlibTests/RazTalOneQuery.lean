/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.OneQuery

@[expose] public section

/-! # Ordinary import consumer for the Raz–Tal one-query readout -/

namespace QatlibTests.RazTalOneQuery

open MeasureTheory
open Qatlib.Papers.BQPvsPHRaz18.OracleSep
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery

/-- The fixed word queries an arbitrary pair of tables once and observes the source score. -/
theorem one_query_two_tables (n : ℕ) (x y : Idx n → Bool) :
    QueryCount (sourceXorWord n) = 1 ∧
      sourceAcceptProb (Sum.elim x y) = (1 + scoreSigns x y) / 2 := by
  exact ⟨(source_xor_word_one_query n).2, source_query_acceptance (Sum.elim x y)⟩

/-- The physical XOR query and the three unitary layers preserve total Born mass. -/
theorem physical_run_normalized (n : ℕ) (z : PIdx n → Bool) :
    Normalized (Run (BitOracleOn (sourceQueryTable z)) (sourceXorWord n) (sourceXorInput n)) :=
  (source_xor_word_one_query n).1.normalized_run (bitOracleOn_unitary _)
    (source_xor_input_normalized n)

/-- The signed Born output witnesses the fixed distribution gap at positive register sizes. -/
theorem born_signed_gap (n : ℕ) (hn : 1 ≤ n) :
    eps n / 2 ≤ |(∫ z, (2 * sourceAcceptProb z - 1) ∂forrelD n (eps n)) -
      ∫ z, (2 * sourceAcceptProb z - 1) ∂uniformSigns (PIdx n)| :=
  source_query_signed_gap n hn

end QatlibTests.RazTalOneQuery
