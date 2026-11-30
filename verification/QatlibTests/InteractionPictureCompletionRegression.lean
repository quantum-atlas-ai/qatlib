/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.RandCompile.ChannelBudget.InteractionPicture
public import Qatlib.Concepts.AmpTransform.LegendreWindow.InteractionPicture

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.InteractionEvo.ComputedGrid
open Qatlib.Concepts.InteractionEvo.EffCosts
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.TimeOrdered
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.InteractionEvo.MeanDerivGrid
open Qatlib.Concepts.AmpTransform.LegendreWindow
open Qatlib.Concepts.RandCompile.ChannelBudget

/-!
# Strict anchor for the interaction-picture construction

This file is the strict anchor of the interaction-picture Dyson construction.
It fixes the three construction goals as statements over the *actual* objects of
the construction and discharges them from the implementation, and it checks
that the implementation introduces no axiom outside the whitelist
`{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false
noncomputable section
namespace QatlibTests.InteractionPictureCompletionRegression
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder

/-! ## The closed-form cutoff, the repeated-time cube, sorting and the actual program -/

/-- The construction goal of this section as a statement over the actual objects: the
source's printed closed-form cutoff and its domain of validity, the exact
alignment of the closed-form grid schedule with the source's Lemma 5, the
transport of the repeated-time cube to the Dyson objects, the sorting device,
and the query count of the actual interaction-picture segment program. -/
def DysonCubeAndSegmentProgram : Prop :=
  (∀ ε, ipPrintedRange ε → 2 ≤ ipPrintedCutoff ε) ∧
  (∀ t Λ χ k, 0 ≤ 16 * t ^ 2 * (χ + Λ ^ 2) * (2 : ℝ) ^ k →
      ipSourceGridCondition t Λ χ k) ∧
  (∀ k x, 0 ≤ x → x ≤ Real.log 2 → ipTruncationTail k x) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] (H : ℝ → Matrix I I ℂ) (t : ℝ) (M k : ℕ),
      ipRepeatedCube H t M k = ipInjectiveCube H t M k + ipCollisionCube H t M k) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] (H : ℝ → Matrix I I ℂ) (t : ℝ) (M k : ℕ)
      (v : Fin k → Fin M), StrictMono v →
      ipSortedWord H t M k v =
        ((List.ofFn (fun i : Fin k => H (t * (v i).val / M))).reverse).prod) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] (H : ℝ → Matrix I I ℂ) (t : ℝ) (M : ℕ),
      ipCollisionCube H t M 2 = ∑ j : Fin M, H (t * j.val / M) * H (t * j.val / M)) ∧
  (∀ (M k : ℕ) (v : Fin k → Fin M),
      List.Pairwise (fun a b => decide (a ≤ b) = true) (ipSortedIndexList M k v)) ∧
  (∀ (M k : ℕ) (v : Fin k → Fin M), StrictMono v →
      ipSortedIndexList M k v = List.ofFn v) ∧
  (∀ p : EffectiveSegmentParameters,
      effectiveQueries (ipSegmentProgram p) = ipSegmentQueries p) ∧
  (∀ (M k : ℕ) (v : Fin k → Fin M),
      (ip25SortSchedule v).length ≤ ip25SortingComparators k) ∧
  (∀ (M k : ℕ) (v : Fin k → Fin M),
      (ip25SortRun (fun a b => decide (a ≤ b)) 0 (List.ofFn v)).1 = ipSortedIndexList M k v)

/-- The construction goal of this section holds. -/
theorem closed_form_cube_sorting_program : DysonCubeAndSegmentProgram := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε h
    exact ipPrintedCutoff_ge_two ε h
  · intro t Λ χ k h
    exact ipSourceGridCondition_holds t Λ χ k h
  · intro k x hx0 hx
    exact ipTruncationTail_holds k x hx0 hx
  · intro I _ _ H t M k
    exact ipRepeatedCube_split H t M k
  · intro I _ _ H t M k v hv
    exact ipSortedWord_of_strict H t M k v hv
  · intro I _ _ H t M
    exact ipCollisionCube_two H t M
  · intro M k v
    exact ipSortedIndexList_pairwise M k v
  · intro M k v hv
    exact ipSortedIndexList_of_strict M k v hv
  · intro p
    exact ipSegmentProgram_queries p
  · intro M k v
    exact ip25_sort_schedule_count_le_budget v
  · intro M k v
    exact ip25_sort_run_eq_sorted_index_list v

/-! ## The multi-segment resource account -/

/-- The construction goal of this section as a statement over the actual objects: the
failure-probability account of the source's Eq. (14), the log/loglog rate of
the cutoff, the interaction-picture gate-rate overhead, and the total query and
gate counts of the actual multi-segment schedule. -/
def MultiSegmentFailureAndResourceBudget : Prop :=
  (∀ L δ, 0 ≤ δ → δ ≤ 1 →
      ipTotalFailure L δ ≤ (L : ℝ) * ipPerSegmentFailure δ) ∧
  (∃ C m0 : ℕ, ∀ k : ℕ, m0 ≤ k →
      ipClosedFormK (k + 8) * Nat.clog 2 (k + 2) ≤ C * (k + 2)) ∧
  (∀ (_p : EffectiveSegmentParameters) (gamma : ℝ) (_hgamma : 0 < gamma)
      (tau delta : ℚ) (nd : ℕ) (CA : ℝ) (_hτ : 0 ≤ tau) (_hδ : 0 < delta) (_hCA : 0 ≤ CA)
      (cost : ℕ → ℕ),
      (∀ j ≤ nd, (cost j : ℝ) ≤ CA * abs (effectiveIPDyadicTime tau nd j) *
          (1 + Real.log (1 + abs (effectiveIPDyadicTime tau nd j) / (delta : ℝ))) ^ gamma + 1) →
      ((∑ j ∈ Finset.range (nd + 1), cost j) : ℝ) ≤
        2 * CA * (tau : ℝ) * (1 + Real.log (1 + (tau : ℝ) / (delta : ℝ))) ^ gamma + (nd + 1)) ∧
  (∀ p : EffectiveSegmentParameters,
      ipTotalQueries p = ipSegmentCount p * ipSegmentQueries p) ∧
  (∀ p : EffectiveSegmentParameters,
      effectiveGates (ipSegmentProgram p) = ipSegmentCopies p)

/-- The construction goal of this section holds. -/
theorem multi_segment_account : MultiSegmentFailureAndResourceBudget := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L δ hδ hδ1
    exact ipTotalFailure_le L δ hδ hδ1
  · exact ipLogLogRate
  · intro p gamma hgamma tau delta nd CA hτ hδ hCA cost hcost
    exact ipGateRateTotal p gamma hgamma tau delta nd CA hτ hδ hCA cost hcost
  · intro p
    rfl
  · intro p
    exact ipSegmentProgram_gates p

/-! ## The sparse application program and the finite access bounds -/

/-- The construction goal of this section as a statement over the actual objects: the
sparse-application program, its oracle-query count, and its exact width and
instruction count. -/
def EffectiveSparseApplication : Prop :=
  (∀ p : EffectiveSparseParameters,
      effectiveQueries (ipSparseProgram p) = ipSparseQueries p) ∧
  (∀ p : EffectiveSparseParameters,
      (ipSparseProgram p).width = p.nd + 2 * p.ns + 2 * p.np) ∧
  (∀ p : EffectiveSparseParameters, (ipSparseProgram p).steps.length = 3)

/-- The construction goal of this section holds. -/
theorem sparse_application : EffectiveSparseApplication := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    exact ipSparseProgram_queries p
  · intro p
    exact (ipSparseProgram_shape p).1
  · intro p
    exact (ipSparseProgram_shape p).2

/-! ## Axiom audit of the anchor -/

-- The closed-form cutoff anchor uses no axiom outside the whitelist.
#print axioms closed_form_cube_sorting_program

-- The multi-segment account anchor uses no axiom outside the whitelist.
#print axioms multi_segment_account

-- The sparse application anchor uses no axiom outside the whitelist.
#print axioms sparse_application

-- The repeated-time cube transport itself is axiom-free.
#print axioms ipRepeatedCube_split

-- The collision characterization of the repeated-time cube is axiom-free.
#print axioms ipCollisionCube_two

-- The actual segment program's query count is axiom-free.
#print axioms ipSegmentProgram_queries


end QatlibTests.InteractionPictureCompletionRegression
/-! ## The refined layer of the interaction-picture construction -/

namespace QatlibTests.InteractionPictureCompletionRegression.Refined
open QatlibTests.InteractionPictureCompletionRegression
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder

/-- The source's printed closed-form cutoff is exactly the corrected closed
form; the correction holds for every accuracy. -/
example (ε : ℝ) : ipPrintedCutoff ε = ip25CorrectedCutoff ε :=
  ip25_printed_cutoff_correction ε

/-- The corrected cutoff is at least two on the source's printed accuracy
range. -/
example (ε : ℝ) (h : ipPrintedRange ε) : 2 ≤ ip25CorrectedCutoff ε :=
  ip25_corrected_cutoff_ge_two ε h

/-- The dyadic accuracy is positive and at most one. -/
example (k : ℕ) : 0 < ip25DyadicAccuracy k ∧ ip25DyadicAccuracy k ≤ 1 :=
  ⟨ip25_dyadic_accuracy_pos k, ip25_dyadic_accuracy_le_one k⟩

/-- The reversible sort of the cube word returns a permutation of the cube
indices. -/
example (M k : ℕ) (v : Fin k → Fin M) : (ipSortedIndexList M k v).length = k :=
  ip25_sorted_index_length M k v

/-- The comparison budget of the reversible sort dominates the number of
sorted elements. -/
example (k : ℕ) : k ≤ ip25SortingComparators k :=
  ip25_sorting_budget_ge_length k

/-- The per-segment TDS Eq. (21) schedule spends exactly two primitive gates
per duplicated oracle copy. -/
example (p : EffectiveSegmentParameters) :
    2 * ipSegmentCopies p = ip26SegmentGateCount p :=
  ip26_segment_gate_count p

/-- The run's query account and the time-selection qubit cost. -/
example (p : EffectiveSegmentParameters) :
    ipTotalQueries p = ipSegmentCount p * ipSegmentCopies p ∧
      ipTotalQubits p = ipSegmentWidth (effectiveLongLocal p) + Nat.clog 2 (ipSegmentCount p) :=
  ⟨ip26_total_queries_exact p, ip26_total_qubits_exact p⟩

/-- The per-segment budgets add up to the total error. -/
example (L : ℕ) (ε : ℝ) (hL : 0 < L) : (L : ℝ) * ipSegmentBudget L ε = ε :=
  ip26_segment_budget_sum L ε hL

/-- The total failure probability is bounded by the source's Eq. (14). -/
example (L : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ipTotalFailure L δ ≤ (L : ℝ) * ipPerSegmentFailure δ :=
  ip26_total_failure_le L δ hδ hδ1

/-- The actual sparse-application program has three steps, the source's
width, and spends two oracle queries. -/
example (p : EffectiveSparseParameters) :
    (ipSparseProgram p).steps.length = ip27SparseStepCount p ∧
      (ipSparseProgram p).width = ip27SparseWidth p ∧
      ipSparseQueries p = 2 :=
  ⟨ip27_sparse_step_count p, ip27_sparse_width p, ip27_sparse_queries p⟩

/-- The LCHS Eq. (11)/S87 three-factor form is exactly the printed product. -/
example (L H : Matrix (Fin 1) (Fin 1) ℂ) (k t : ℝ) :
    ipLchsThreeFactor (Fin 1) L H k t
      = HamiltonianEvolution (k • L) t *
        orderedEvolution (fun u => Complex.I • interactionGenerator (k • L) (fun _ => H) u) 0 t *
        HamiltonianEvolution (-(k • L)) t :=
  ip27_three_factor_exact L H k t

/-- The per-parameter query rate of the actual access: the source's
log/loglog rate, inherited by the actual program. -/
example (p : EffectiveSegmentParameters) :
    ipTotalQueries p = ipSegmentCount p * ip26SegmentQueryRate p.precision ∧
      (∃ C m0 : ℕ, ∀ k : ℕ, m0 ≤ k →
        (ipSegmentCount p * computedDysonCutoff (k + 8)) * Nat.clog 2 (k + 2)
          ≤ C * (k + 2) * ipSegmentCount p) :=
  ⟨ip26_actual_query_count p, ip26_query_rate_logloglog p⟩

/-- The auxiliary-bit rate of the time selection. -/
example (L : ℕ) :
    ip26AuxBitRate L = Nat.clog 2 L ∧ L ≤ 2 ^ (ip26AuxBitRate L) ∧
      ip26AuxBitRate L ≤ Nat.log 2 L + 1 :=
  ip26_aux_bit_rate L

/-- The auxiliary qubits of the actual program are the time-selection rate on
top of the segment width. -/
example (p : EffectiveSegmentParameters) :
    ipTotalQubits p = ipSegmentWidth (effectiveLongLocal p) + ip26AuxBitRate (ipSegmentCount p) :=
  ip26_actual_aux_bits p

/-- The diagonally dominant application: the diagonal part is classical, so
the oracle-query count is the one of the sparse application, and the diagonal
part costs exactly one phase per diagonal entry. -/
example (p : EffectiveSparseParameters) :
    (ip27DiagonalProgram p).steps.length = ip27DiagonalTotalGates p ∧
      ip27ProgramQueries (ip27DiagonalProgram p) = ip27ProgramQueries (ipSparseProgram p) ∧
      ip27DiagonalQueries p = 0 ∧
      (ip27DiagonalProgram p).width = (ipSparseProgram p).width :=
  ⟨ip27_diagonal_step_count p, (ip27_diagonal_queries p).1, (ip27_diagonal_queries p).2,
    ip27_diagonal_width p⟩

/-- **The corrected cutoff and sorting endpoint.** -/
example : (∀ ε : ℝ, ipPrintedCutoff ε = ip25CorrectedCutoff ε) ∧
    (∀ ε : ℝ, ipPrintedRange ε → 2 ≤ ip25CorrectedCutoff ε) ∧
    (∀ k : ℕ, 0 < ip25DyadicAccuracy k) ∧
    (∀ k : ℕ, ip25DyadicAccuracy k ≤ 1) ∧
    (∀ (M k : ℕ) (v : Fin k → Fin M), (ipSortedIndexList M k v).length = k) ∧
    (∀ k : ℕ, k ≤ ip25SortingComparators k) ∧
    (∀ (M k : ℕ) (i j : Fin k) (v : Fin k → Fin M),
      ip25IndexSwap i j (ip25IndexSwap i j v) = v) ∧
    (∀ (M k : ℕ) (i j : Fin k) (v : Fin k → Fin M),
      (ip25IndexCompare i j v) i ≤ (ip25IndexCompare i j v) j) ∧
    (∀ (M k : ℕ) (i j : Fin k) (v : Fin k → Fin M),
      ip25IndexCompare i j (ip25IndexCompare i j v) = ip25IndexCompare i j v) ∧
    (∀ (M k : ℕ) (i j : Fin k) (v : Fin k → Fin M),
      ∃ σ : Fin k → Fin k, (∀ p, σ (σ p) = p) ∧ ip25IndexCompare i j v = fun p => v (σ p)) ∧
    (∀ (M k : ℕ) (v : Fin k → Fin M), ip25IndexReverse (ip25IndexReverse v) = v) ∧
    (∀ (M k : ℕ) (v : Fin k → Fin M),
      (ip25SortSchedule v).length ≤ ip25SortingComparators k) ∧
    (∀ (M k : ℕ) (v : Fin k → Fin M),
      (ip25SortRun (fun a b => decide (a ≤ b)) 0 (List.ofFn v)).1 = ipSortedIndexList M k v) ∧
    (∀ (M k : ℕ) (v : Fin k → Fin M),
      (ip25SortSchedule v).length ≤ k * Nat.clog 2 k) :=
  Qatlib.Concepts.AmpTransform.LegendreWindow.clause25_interactionPicture_endpoint

/-- **The comparison schedule of the reversible sort, measured on an actual
cube word.**  The construction computes the schedule of the sort of a
four-element cube word whose grid times repeat, the schedule is the classical
merge sort's comparison schedule, its length is the measured comparison count
and it fits the source's comparison budget; the sorted array the schedule
produces is the published sort's output. -/
example (v : Fin 4 → Fin 3) :
    (ip25SortSchedule v).length ≤ ip25SortingComparators 4 ∧
      (ip25SortSchedule v).length ≤ 4 * Nat.clog 2 4 ∧
      (ip25SortRun (fun a b => decide (a ≤ b)) 0 (List.ofFn v)).1 = ipSortedIndexList 3 4 v :=
  ⟨ip25_sort_schedule_count_le_budget v, ip25_sort_schedule_count_le_clog v,
    ip25_sort_run_eq_sorted_index_list v⟩

/-- A concrete cube word with repeated grid times: the grid times are
`1, 0, 1, 2` in the order of the register positions. -/
def repeatedCubeWord : Fin 4 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩

/-- **The comparison schedule on a concrete cube word with repeated grid
times.**  The measured comparison count of the classical merge sort of the
word `1, 0, 1, 2` is the one the construction computes. -/
example : (ip25SortSchedule repeatedCubeWord).length = 4 := by
  rfl

/-- **The degenerate cube words.**  The empty cube word and the one-element
cube word have an empty comparison schedule, and the schedule of the
one-element word is inside the budget. -/
example : (ip25SortSchedule (fun i : Fin 0 => (i.elim0 : Fin 3))).length = 0 ∧
    (ip25SortSchedule (fun _ : Fin 1 => (⟨0, by decide⟩ : Fin 3))).length = 0 ∧
    (ip25SortSchedule (fun _ : Fin 1 => (⟨0, by decide⟩ : Fin 3))).length
      ≤ ip25SortingComparators 1 := by
  constructor
  · rfl
  constructor
  · rfl
  · exact ip25_sort_schedule_count_le_budget (fun _ : Fin 1 => (⟨0, by decide⟩ : Fin 3))

/-- **The reversible comparator of the source's quantum sort.**  The Fredkin
gate of the index register is its own inverse, the comparator orders the pair
and is idempotent, and it only relabels the grid times.  The anchor exercises
the gates on a nontrivial index register, on the degenerate register with a
single position, and on the equal-entry case where no swap may happen. -/
example : ∀ (M k : ℕ) (i j : Fin k) (v : Fin k → Fin M),
    ip25IndexSwap i j (ip25IndexSwap i j v) = v ∧
    (ip25IndexCompare i j v) i ≤ (ip25IndexCompare i j v) j ∧
    ip25IndexCompare i j (ip25IndexCompare i j v) = ip25IndexCompare i j v := by
  intro M k i j v
  exact ⟨ip25_index_swap_involutive i j v, ip25_index_compare_order i j v,
    ip25_index_compare_idem i j v⟩

/-- **The multi-segment resource endpoint.**

The endpoint now also carries the source's *non-binary* parameterisation of its
Theorem 3 / Corollary 4 rate: the cutoff is the ceiling of the accuracy-indexed
rate, the cutoff is within one unit above that rate, the rate is positive and
above one on the source's printed accuracy range, the rate is exactly the
source's `log(1/ε) / log log(1/ε)` shape, the dyadic parameterisation reads
the same rate at the dyadic accuracy, and the non-binary rate stands next to
the program's exact query and auxiliary-bit accounts. -/
example : (∀ p : EffectiveSegmentParameters, 2 * ipSegmentCopies p = ip26SegmentGateCount p) ∧
    (∀ p : EffectiveSegmentParameters,
      ipTotalQueries p = ipSegmentCount p * ipSegmentCopies p) ∧
    (∀ p : EffectiveSegmentParameters,
      ipTotalQubits p = ipSegmentWidth (effectiveLongLocal p) + Nat.clog 2 (ipSegmentCount p)) ∧
    (∀ (L : ℕ) (ε : ℝ), 0 < L → (L : ℝ) * ipSegmentBudget L ε = ε) ∧
    (∀ (L : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
      ipTotalFailure L δ ≤ (L : ℝ) * ipPerSegmentFailure δ) ∧
    (∀ p : EffectiveSegmentParameters,
      ipTotalQueries p = ipSegmentCount p * ip26SegmentQueryRate p.precision) ∧
    (∀ p : EffectiveSegmentParameters, ∃ C m0 : ℕ, ∀ k : ℕ, m0 ≤ k →
      (ipSegmentCount p * computedDysonCutoff (k + 8)) * Nat.clog 2 (k + 2)
        ≤ C * (k + 2) * ipSegmentCount p) ∧
    (∀ L : ℕ, ip26AuxBitRate L = Nat.clog 2 L ∧ L ≤ 2 ^ (ip26AuxBitRate L) ∧
      ip26AuxBitRate L ≤ Nat.log 2 L + 1) ∧
    (∀ p : EffectiveSegmentParameters,
      ipTotalQubits p = ipSegmentWidth (effectiveLongLocal p) + ip26AuxBitRate (ipSegmentCount p)) ∧
    (∀ ε : ℝ, ip25CorrectedCutoff ε = Nat.ceil (ip26NonBinaryRate ε)) ∧
    (∀ ε : ℝ, 0 < ip26NonBinaryRate ε →
      ip26NonBinaryRate ε ≤ (ip25CorrectedCutoff ε : ℝ) ∧
        (ip25CorrectedCutoff ε : ℝ) < ip26NonBinaryRate ε + 1) ∧
    (∀ ε : ℝ, ipPrintedRange ε → 0 < ip26NonBinaryRate ε) ∧
    (∀ ε : ℝ, ipPrintedRange ε → 1 < ip26NonBinaryRate ε) ∧
    (∀ ε : ℝ, 0 < ε →
      ip26NonBinaryRate ε
        = 2 * (Real.log (1 / ε) + Real.log 2) / Real.log (Real.log (1 / ε) + Real.log 2)) ∧
    (∀ k : ℕ, ip26NonBinaryRate (ip25DyadicAccuracy k)
      = 2 * ((k + 1) * Real.log 2) / Real.log ((k + 1) * Real.log 2)) ∧
    (∀ p : EffectiveSegmentParameters,
      ipTotalQueries p = ipSegmentCount p * ip26SegmentQueryRate p.precision) ∧
    (∀ p : EffectiveSegmentParameters,
      ipTotalQubits p = ipSegmentWidth (effectiveLongLocal p)
        + ip26AuxBitRate (ipSegmentCount p)) ∧
    (∀ p : EffectiveSegmentParameters,
      ip26NonBinaryRate (ip25DyadicAccuracy p.precision)
        = 2 * ((p.precision + 1) * Real.log 2) / Real.log ((p.precision + 1) * Real.log 2)) ∧
    (∀ p : EffectiveSegmentParameters,
      ip25CorrectedCutoff (ip25DyadicAccuracy p.precision)
        = Nat.ceil (ip26NonBinaryRate (ip25DyadicAccuracy p.precision))) :=
  clause26_endpoint

/-- The source's non-binary rate at a nontrivial accuracy, with the source's
printed range entered explicitly. -/
example (ε : ℝ) (h : ipPrintedRange ε) :
    0 < ip26NonBinaryRate ε ∧ 1 < ip26NonBinaryRate ε ∧
      ip25CorrectedCutoff ε = Nat.ceil (ip26NonBinaryRate ε) :=
  ⟨ip26_rate_pos ε h, ip26_rate_gt_one ε h, ip26_rate_is_cutoff ε⟩

/-- The non-binary rate and the exact ledgers of an actual program. -/
example (p : EffectiveSegmentParameters) :
    ipTotalQueries p = ipSegmentCount p * ip26SegmentQueryRate p.precision ∧
      ipTotalQubits p = ipSegmentWidth (effectiveLongLocal p)
        + ip26AuxBitRate (ipSegmentCount p) ∧
      ip26NonBinaryRate (ip25DyadicAccuracy p.precision)
        = 2 * ((p.precision + 1) * Real.log 2) / Real.log ((p.precision + 1) * Real.log 2) ∧
      ip25CorrectedCutoff (ip25DyadicAccuracy p.precision)
        = Nat.ceil (ip26NonBinaryRate (ip25DyadicAccuracy p.precision)) :=
  ip26_rate_ledger p

/-- **The sparse application endpoint.** -/
example : (∀ p : EffectiveSparseParameters,
      (ipSparseProgram p).steps.length = ip27SparseStepCount p) ∧
    (∀ p : EffectiveSparseParameters,
      (ipSparseProgram p).width = ip27SparseWidth p) ∧
    (∀ p : EffectiveSparseParameters, ipSparseQueries p = 2) ∧
    (∀ p : EffectiveSparseParameters, ip27ProgramQueries (ipSparseProgram p) = ipSparseQueries p) ∧
    (∀ p : EffectiveSparseParameters,
      (ip27DiagonalProgram p).steps.length = ip27DiagonalTotalGates p) ∧
    (∀ p : EffectiveSparseParameters,
      ip27ProgramQueries (ip27DiagonalProgram p) = ip27ProgramQueries (ipSparseProgram p) ∧
        ip27DiagonalQueries p = 0) ∧
    (∀ p : EffectiveSparseParameters,
      (ip27DiagonalProgram p).width = (ipSparseProgram p).width) :=
  clause27_endpoint

-- The `Next` layer statements are axiom-free.
#print axioms Qatlib.Concepts.AmpTransform.LegendreWindow.clause25_interactionPicture_endpoint
#print axioms ip25_index_swap_involutive
#print axioms ip25_index_compare_order
#print axioms ip25_index_compare_idem
#print axioms ip25_index_compare_is_permutation
#print axioms ip25_index_reverse_involutive
#print axioms clause26_endpoint
#print axioms clause27_endpoint
#print axioms ip26_rate_is_cutoff
#print axioms ip26_rate_ceiling_bounds
#print axioms ip26_rate_pos
#print axioms ip26_rate_gt_one
#print axioms ip26_rate_in_log_terms
#print axioms ip26_rate_dyadic
#print axioms ip26_rate_ledger
#print axioms ip25_sort_schedule_count_le_budget
#print axioms ip25_sort_run_eq_sorted_index_list
#print axioms ip25_sort_schedule_count_le_clog
#print axioms ip25_merge_run_eq_merge
#print axioms ip25_merge_run_count
#print axioms ip25_sort_run_eq_mergeSort
#print axioms ip25_sort_run_count
#print axioms ip25_merge_run_positions_lt
#print axioms ip25_clog_le_log2
#print axioms ip25_clog_half
#print axioms ip25_clog_mono

-- The bitonic sorting network of the source uses no axiom outside the
-- whitelist.
#print axioms ip25BitonicMerge_length
#print axioms ip25BitonicSort_length
#print axioms ip25BitonicSortDir_length
#print axioms ip25BitonicMerge_positions_lt
#print axioms ip25BitonicSort_positions_lt
#print axioms ip25BitonicSortDir_positions_lt
#print axioms ip25BitonicMerge_gate_ordered
#print axioms ip25BitonicSort_gate_ordered
#print axioms ip25BitonicSortDir_gate_ordered
#print axioms ip25BitonicComparator_ascending
#print axioms ip25BitonicComparator_descending
#print axioms ip25BitonicComparator_is_permutation
#print axioms ip25BitonicSort_exceeds_budget
#print axioms ip25_bitonic_network_endpoint
-- The 0-1 run semantics of the gate schedule (the foundation of the sorting
-- correctness of the network).
#print axioms ip25BoolGate_apply_of_ne
#print axioms ip25BoolRun_of_not_mem
#print axioms ip25BoolRun_congr
#print axioms ip25BoolRun_get
#print axioms ip25BoolHalfCleanerGates_disjoint
/-! ## The bitonic sorting network of the source

The source's own reversible sorting device is the *quantum bitonic sorting
network* of appendix C.  The comparison budget `ip25SortingComparators` is the
comparison count of the *classical merge sort*; the bitonic network is a
different device.  This section checks the bitonic network as an actual
object: its explicit gate schedule, its gate count (the source's
`(k/4)·m·(m+1)`), the position bound of its gates, the per-gate
correspondence with the reversible comparator, and the deviation of
its budget from the merge-sort budget. -/

/-- **The bitonic sorting network of the source.** -/
def BitonicSortingNetwork : Prop :=
  (∀ m : ℕ, 2 ≤ m → (ip25BitonicSort m).length = 2 ^ (m - 2) * m * (m + 1)) ∧
  (∀ (m : ℕ) (g : Ip25BitonicGate), g ∈ ip25BitonicSort m →
    g.i < g.j ∧ g.i < 2 ^ m ∧ g.j < 2 ^ m) ∧
  (∀ (M m : ℕ) (g : Ip25BitonicGate) (hg : g.i < 2 ^ m ∧ g.j < 2 ^ m),
    g ∈ ip25BitonicSort m →
    ∀ v : Fin (2 ^ m) → Fin M,
      g.up →
        (ip25BitonicComparator g hg v) ⟨g.i, hg.1⟩
          ≤ (ip25BitonicComparator g hg v) ⟨g.j, hg.2⟩) ∧
  (∀ m : ℕ, 5 ≤ m → (ip25BitonicSort m).length > ip25SortingComparators (2 ^ m))

/-- The 0-1 action of the ascending bitonic sorting network on the 4-wire
register whose ones are the two upper wires. -/
def ip25BitonicSort01 (up : Bool) (v : ℕ → Bool) : List Bool :=
  List.ofFn fun (j : Fin 4) => ip25BoolRun (ip25BitonicSortDir 2 up) v j.val

/-- The ascending bitonic sorting network leaves the 4-wire register
`[false, false, true, true]` sorted, and moves the register
`[true, false, true, false]` to a sorted one. -/
theorem ip25_bitonic_sort01_behaviour :
    ip25BitonicSort01 true (fun i => decide (2 ≤ i)) = [false, false, true, true] ∧
      ip25BitonicSort01 true (fun i => decide (i = 0 ∨ i = 2))
        = [false, false, true, true] := by
  decide

/-- The descending bitonic sorting network leaves the 4-wire register
`[true, true, false, false]` in descending order. -/
theorem ip25_bitonic_sort01_descending :
    ip25BitonicSort01 false (fun i => decide (i < 2)) = [true, true, false, false] := by
  decide

/-- The degenerate case: the network on a single wire is the identity. -/
theorem ip25_bitonic_sort01_degenerate :
    ip25BoolRun (ip25BitonicSort 0) (fun i => decide (i = 0)) 0 = true := by
  rfl

/-- The bitonic sorting network of the source holds. -/
theorem bitonic_network : BitonicSortingNetwork := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    exact ip25BitonicSort_length m hm
  · intro m g hg
    exact ip25_bitonic_network_endpoint m g hg
  · intro M m g hg hmem v hup
    exact ip25BitonicComparator_ascending g hg v hup
  · intro m hm
    exact ip25BitonicSort_exceeds_budget m hm


end QatlibTests.InteractionPictureCompletionRegression.Refined
