/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.OrdinaryQueryLowerBound
import Qatlib.Concepts.Query.Oracles.QueryModelSpace.SpaceTransport.MaskedBitQueries
import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs

@[expose] public section

/-!
# Existence of an optimal exact threshold-search word

At every positive size, full interrogation stores the ordinary input in a clean
workspace. The threshold function determines the marked position uniquely. This
gives a finite-cost witness for the minimization used with the lower bound of
[ChildsLee2008], §3.
-/

set_option autoImplicit false

open scoped ENNReal
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.QueryComplexity.AdversarySearch (workspaceBitOracle)
open Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs (basis_probability)
open Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.Reader
open Qatlib.Concepts.QueryModelSpace.SpaceTransport

namespace Qatlib.Papers.AdversarySrch07.MainResults

/-- The values at two proposed thresholds distinguish the thresholds when they differ. -/
private theorem threshold_injective {n : ℕ} : Function.Injective (@thresholdBit n) := by
  intro w v h
  apply Fin.ext
  exact le_antisymm (by simpa [thresholdBit] using congrFun h v)
    (by simpa [thresholdBit] using (congrFun h w).symm)

/-- Decode a threshold truth table if the table has the required monotone form. -/
private noncomputable def decodeThreshold {n : ℕ} (bits : Fin n → Bool) : Option (Fin n) := by
  classical
  exact if h : ∃ w, thresholdBit w = bits then some h.choose else none

/-- A genuine threshold truth table decodes to its unique marked position. -/
private theorem decode_threshold_exact {n : ℕ} (w : Fin n) :
    decodeThreshold (thresholdBit w) = some w := by
  classical
  have h : ∃ v, thresholdBit v = thresholdBit w := ⟨w, rfl⟩
  simp only [decodeThreshold, dite_eq_left h, Option.some.injEq]
  exact threshold_injective h.choose_spec

/-- For a nonempty ordered list there exists a normalized, input-independent
exact threshold algorithm whose actual word uses exactly one query per coordinate. -/
theorem exists_exact_threshold_reader {n : ℕ} (hn : 0 < n) :
    ∃ A : ExactThresholdAlgorithm n, QueryCount A.word = n := by
  classical
  let j : Fin n := ⟨0, hn⟩
  let W := Fin n → Bool
  let e := bitOracleWorkspaceEquiv (Fin n) W
  let C := readAll j
  let ψ : QState ((Fin n × Bool) × W) :=
    Qatlib.Foundations.PureStateMath.Ket ((j, false), fun _ => false)
  let label := fun z : (Fin n × W) × Bool => decodeThreshold (e z).2
  have res := relabelCircuit_legality_resources e.symm C
  have hC := readAll_resources j
  have success (w : Fin n) :
      MeasureProb (Run (BitOracleOn (fun p : Fin n × W => thresholdBit w p.1))
        (relabelCircuit e.symm C) (relabelState e.symm ψ))
        (Finset.univ.filter (fun z => label z = some w)) = 1 := by
    let S : Finset ((Fin n × Bool) × W) := Finset.univ.filter (fun z => decodeThreshold z.2 = some w)
    have hm : relabelGate e (BitOracleOn (fun p : Fin n × W => thresholdBit w p.1)) =
        workspaceBitOracle (W := W) (thresholdBit w) := bitOracleOn_fst_reindex (thresholdBit w)
    have ho : relabelGate e.symm (workspaceBitOracle (W := W) (thresholdBit w)) =
        BitOracleOn (fun p : Fin n × W => thresholdBit w p.1) := by
      rw [← hm, relabelGate_symm]
    have hevent : S.map e.symm.toEmbedding = Finset.univ.filter (fun z => label z = some w) := by
      ext z
      constructor
      · intro hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
        simpa [label] using (Finset.mem_filter.mp hv).2
      · intro hz
        exact Finset.mem_map.mpr ⟨e z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, e.symm_apply_apply z⟩
    have h := (run_relabelCircuit_readout e.symm (workspaceBitOracle (W := W) (thresholdBit w)) C ψ S).2
    rw [ho, hevent] at h
    rw [h]
    change MeasureProb (Run _ (readAll j)
      (Qatlib.Foundations.PureStateMath.Ket ((j, false), fun _ => false))) S = 1
    rw [readAll_run, basis_probability]
    simp [S, decode_threshold_exact]
  let reader : ExactThresholdAlgorithm n :=
    { work := ⟨W, inferInstance, inferInstance⟩
      word := relabelCircuit e.symm C
      legal := res.1.mpr hC.1
      initial := relabelState e.symm ψ
      normalized := normalized_relabelState e.symm (normalized_ket _)
      readout := label
      success := success }
  refine ⟨reader, ?_⟩
  exact res.2.1.trans (by simpa only [Fintype.card_fin] using hC.2.1)

/-- At every positive size the infimum over ordinary exact algorithms is attained
by a finite word. -/
theorem exists_optimal_threshold_algorithm {n : ℕ} (hn : 0 < n) :
    ∃ A : ExactThresholdAlgorithm n, thresholdExactQueries n = (QueryCount A.word : ℝ≥0∞) ∧
      ∀ B : ExactThresholdAlgorithm n, QueryCount A.word ≤ QueryCount B.word := by
  obtain ⟨A, _⟩ := exists_exact_threshold_reader hn
  exact threshold_query_minimum ⟨A⟩

/-- The minimum query count at positive size is at most the cost of reading the full table. -/
theorem threshold_exact_queries_le_size {n : ℕ} (hn : 0 < n) :
    thresholdExactQueries n ≤ (n : ℝ≥0∞) := by
  obtain ⟨A, hmin, hleast⟩ := exists_optimal_threshold_algorithm hn
  obtain ⟨B, hcost⟩ := exists_exact_threshold_reader hn
  rw [hmin]
  exact_mod_cast (hleast B).trans_eq hcost

/-- A singleton threshold instance is identified by a fixed readout of the empty word. -/
theorem threshold_exact_queries_one : thresholdExactQueries 1 = 0 := by
  let A : ExactThresholdAlgorithm 1 :=
    { work := ⟨Unit, inferInstance, inferInstance⟩
      word := []
      legal := isUnitaryCircuit_nil
      initial := Qatlib.Foundations.PureStateMath.Ket (((0 : Fin 1), ()), false)
      normalized := normalized_ket _
      readout := fun _ => some 0
      success := by
        intro w
        have hw : w = 0 := Subsingleton.elim _ _
        subst w
        simp [measureProb_univ (normalized_ket (((0 : Fin 1), ()), false))] }
  obtain ⟨B, hmin, hleast⟩ := threshold_query_minimum ⟨A⟩
  have hcost : QueryCount A.word = 0 := rfl
  have hz : QueryCount B.word = 0 := Nat.eq_zero_of_le_zero ((hleast A).trans_eq hcost)
  simp only [hmin, hz, Nat.cast_zero]

end Qatlib.Papers.AdversarySrch07.MainResults
