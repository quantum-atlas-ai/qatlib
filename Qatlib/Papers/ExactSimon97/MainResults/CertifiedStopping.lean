/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ExactSimon97.MainResults.ActualSimonTrial
public import Qatlib.Papers.ExactSimon97.MainResults.BasisAlgorithm
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.BooleanRecoveryTail
import Mathlib.Data.List.Find

@[expose] public section

/-!
# Rank-free stopping by checking a kernel basis

For the Boolean sampling and elimination of [BrassardHoyer1997], Propositions 1–2
and Theorem 3, each observed prefix gives a candidate kernel. Testing its basis
against the zero-input oracle value certifies completion without the annihilator
rank. The certificate uses ordinary oracle access and independent Fourier draws.
-/

set_option autoImplicit false

namespace Qatlib.Papers.ExactSimon97.CertifiedStopping

open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.HspRecovery.Distinguisher
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Papers.ExactSimon97.MainResults
open Qatlib.Concepts.WalkFind.UniformThree
open Qatlib.Concepts.WalkFind.UniformThree.FiniteAbelian
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.WalshMoment.Forrelation
open scoped BigOperators Classical ENNReal

/-- Compute the candidate subgroup basis by Boolean elimination and back substitution. -/
def candidateBasis {n : ℕ} (rows : List (Reg n)) : List (Reg n) :=
  booleanKernelBasis (booleanEchelonRun rows).pivots

/-- The verification query word consists of zero followed by the candidate generators. -/
def verificationInputs {n : ℕ} (rows : List (Reg n)) : List (BooleanVec n) :=
  0 :: (candidateBasis rows).map (regBooleanEquiv n)

/-- Each entry in the verification word can be read by one additive oracle
instruction on a fresh zero answer register. -/
theorem verification_query_run {n : ℕ} {R : Type} [AddCommGroup R] [Fintype R]
    [DecidableEq R] (f : BooleanVec n → R) (x : BooleanVec n) :
    Run (AddOracle f) ([.query] : Circuit (BooleanVec n × R)) (Ket (x, 0)) =
      Ket (x, f x) := by
  simpa only [run_query, run_nil, zero_add] using applyGate_addOracle_ket f x (0 : R)

/-- Read zero and all candidate generators, then check their output labels for equality. -/
def certifies {n : ℕ} {R : Type} [DecidableEq R]
    (f : BooleanVec n → R) (rows : List (Reg n)) : Bool :=
  match (verificationInputs rows).map f with
  | [] => false
  | zeroLabel :: labels => labels.all fun label => decide (label = zeroLabel)

/-- Search for the first certified prefix, including the empty prefix. -/
def certifiedStop {n : ℕ} {R : Type} [DecidableEq R]
    (f : BooleanVec n → R) (rows : List (Reg n)) : Option ℕ :=
  (List.range (rows.length + 1)).find? fun k => certifies f (rows.take k)

/-- A basis check succeeds exactly when the candidate kernel lies in the hidden subgroup. -/
theorem certifies_iff {n : ℕ} {R : Type} [DecidableEq R]
    (f : BooleanVec n → R) (H : AddSubgroup (BooleanVec n))
    (hf : HidesSubgroup f H) (rows : List (Reg n)) :
    certifies f rows = true ↔ booleanPivotKernel (booleanEchelonRun rows).pivots ≤ H := by
  have hspan := (boolean_gaussian_kernel_basis _
    (boolean_gaussian_actual_echelon rows).1).2.2.1
  unfold booleanRowsSpan at hspan
  have hc (v : Reg n) : f (regBooleanEquiv n v) = f 0 ↔ regBooleanEquiv n v ∈ H := by
    simpa using hf (regBooleanEquiv n v) 0
  simp only [certifies, verificationInputs, List.map_cons, List.map_map,
    List.all_eq_true, List.mem_map, Function.comp_apply, decide_eq_true_eq]
  rw [← hspan]
  constructor
  · intro h
    rw [AddSubgroup.closure_le]
    rintro _ ⟨v, hv, rfl⟩
    exact (hc v).mp (h _ ⟨v, hv, rfl⟩)
  · rintro h _ ⟨v, hv, rfl⟩
    exact (hc v).mpr (h (mem_booleanRowsSpan_of_mem hv))

/-- The checked prefix is within the available record and passes the check. -/
theorem certifiedStop_spec {n : ℕ} {R : Type} [DecidableEq R]
    (f : BooleanVec n → R) (rows : List (Reg n)) (k : ℕ)
    (h : certifiedStop f rows = some k) :
    k ≤ rows.length ∧ certifies f (rows.take k) = true := by
  unfold certifiedStop at h
  refine ⟨Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some h)), ?_⟩
  exact List.find?_some (p := fun j => certifies f (rows.take j)) h

/-- Extending a record cannot change an already observed stopping time. -/
theorem certifiedStop_append {n : ℕ} {R : Type} [DecidableEq R]
    (f : BooleanVec n → R) (rows more : List (Reg n)) {k : ℕ}
    (hk : certifiedStop f rows = some k) : certifiedStop f (rows ++ more) = some k := by
  have hp : List.range (rows.length + 1) <+: List.range ((rows ++ more).length + 1) := by
    have h := List.take_prefix (rows.length + 1) (List.range ((rows ++ more).length + 1))
    simpa only [List.take_range, min_eq_left (by simp : rows.length + 1 ≤
      (rows ++ more).length + 1)] using h
  apply hp.find?_eq_some
  unfold certifiedStop at hk
  rw [List.find?_congr (p₂ := fun j => certifies f (rows.take j)) (fun j hj => by
    rw [List.take_append_of_le_length (by have := List.mem_range.mp hj; omega)])]
  exact hk

/-- On supported Fourier samples, a successful check recovers the hidden subgroup
and its basis length determines the hidden dimension. -/
theorem certified_rank_recovery {n : ℕ} {R : Type} [DecidableEq R]
    (f : BooleanVec n → R) (H : AddSubgroup (BooleanVec n))
    (hf : HidesSubgroup f H) (rows : List (Reg n))
    (hs : ∀ v ∈ rows, regBooleanEquiv n v ∈ booleanOrthogonal H)
    (hc : certifies f rows = true) :
    booleanRowsSpan (candidateBasis rows) = H ∧
      Fintype.card H = 2 ^ (candidateBasis rows).length := by
  obtain ⟨hech, hspan, -⟩ := boolean_gaussian_actual_echelon rows
  have hker : booleanPivotKernel (booleanEchelonRun rows).pivots = H := by
    refine le_antisymm ((certifies_iff f H hf rows).mp hc) ?_
    rw [booleanPivotKernel_eq_booleanOrthogonal_span, hspan]
    have hr : booleanRowsSpan rows ≤ booleanOrthogonal H := by
      unfold booleanRowsSpan
      rw [AddSubgroup.closure_le]
      rintro _ ⟨v, hv, rfl⟩
      exact hs v hv
    intro x hx
    rw [mem_booleanOrthogonal]
    intro y
    rw [booleanDot_comm']
    exact (mem_booleanOrthogonal H y).mp (hr y.property) ⟨x, hx⟩
  refine ⟨((boolean_gaussian_kernel_basis _ hech).2.2.1).trans hker, ?_⟩
  rw [← hker]
  exact booleanPivotKernel_card_eq_two_pow _ hech

/-- Convert the measured character indices to the input of the Boolean decoder. -/
noncomputable def measuredRows {n m : ℕ} (xs : Fin m → AddChar (BooleanVec n) ℂ) :
    List (Reg n) := List.ofFn (simonRecordBits xs)

/-- A stop on a positive-mass record of actual fresh measurements recovers the promised
subgroup and its dimension at the returned prefix. -/
theorem born_stop_recovers_rank {n m : ℕ} {R : Type} [AddCommGroup R] [Fintype R]
    [DecidableEq R] (f : BooleanVec n → R) (H : AddSubgroup (BooleanVec n))
    (hf : HidesSubgroup f H) (xs : Fin m → AddChar (BooleanVec n) ℂ)
    (hmass : hiddenSubgroupFreshSamples f (booleanCharacterEquiv n).toEquiv m xs ≠ 0)
    {k : ℕ} (hk : certifiedStop f (measuredRows xs) = some k) :
    booleanRowsSpan (candidateBasis ((measuredRows xs).take k)) = H ∧
      Fintype.card H = 2 ^ (candidateBasis ((measuredRows xs).take k)).length := by
  apply certified_rank_recovery f H hf _ _ (certifiedStop_spec f _ k hk).2
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hv)
  rw [congrFun (regBooleanEquiv_simonRecordBits xs) i]
  exact hiddenSubgroupFreshSamples_boolean_supported_of_ne_zero f H hf _ xs hmass i

/-- The probability of still awaiting a certificate after the ambient width plus
the slack draws is at most two to the negative slack. The cutoff uses only
ambient width, even for a subgroup of unknown dimension. -/
theorem born_stop_tail_le {n : ℕ} {R : Type} [AddCommGroup R] [Fintype R]
    [DecidableEq R] (f : BooleanVec n → R) (H : AddSubgroup (BooleanVec n))
    (hf : HidesSubgroup f H) (slack : ℕ) :
    (∑ xs ∈ Finset.univ.filter
      (fun xs : Fin (n + slack) → AddChar (BooleanVec n) ℂ =>
        certifiedStop f (measuredRows xs) = none),
      hiddenSubgroupFreshSamples f (booleanCharacterEquiv n).toEquiv (n + slack) xs) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ slack) := by
  classical
  have hbound : ENNReal.ofReal ((2 ^ booleanOrthogonalRank H - 1) / 2 ^ (n + slack)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ slack) :=
    ENNReal.ofReal_le_ofReal (simon_accessible_real_bound
      ((Submodule.finrank_le (booleanOrthogonalSubmodule H)).trans
        (by simp [BooleanVec, Module.finrank_fintype_fun_eq_card])))
  refine le_trans ?_ ((hiddenSubgroupFreshSamples_boolean_failure_le_rank f H hf
    (booleanCharacterEquiv n).toEquiv (n + slack)).trans hbound)
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro xs hxs
      have hnone := (Finset.mem_filter.mp hxs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro heq
      have hc : certifies f (measuredRows xs) = true := by
        apply (certifies_iff f H hf _).mpr
        unfold measuredRows
        rw [boolean_gaussian_record_kernel, regBooleanEquiv_simonRecordBits, heq]
      have he := List.find?_eq_none.mp hnone (measuredRows xs).length
        (List.mem_range.mpr (Nat.lt_succ_self _))
      simp [hc] at he
    · intro _ _ _
      exact by simp

/-- The elimination and back-substitution bit-operation ledger of one check. -/
def checkBitOps {n : ℕ} (rows : List (Reg n)) : ℕ :=
  (booleanEchelonRun rows).bitOps +
    (booleanKernelBasisFull (booleanEchelonRun rows).pivots).2

/-- One check reads zero and one label per free column and has the stated elimination budget. -/
theorem check_cost_le {n : ℕ} (rows : List (Reg n)) :
    (verificationInputs rows).length ≤ n + 1 ∧
    checkBitOps rows ≤ rows.length * (4 * n ^ 2 + 4 * n) +
      (n + n * (n * (2 + 5 * n))) := by
  have hb := (boolean_gaussian_kernel_basis _
    (boolean_gaussian_actual_echelon rows).1).2.2.2
  have hl := Finset.card_filter_le Finset.univ
    (fun i : Fin n => (booleanEchelonRun rows).pivots i = none)
  simp only [Finset.card_univ, Fintype.card_fin] at hl
  refine ⟨?_, Nat.add_le_add (proposition1_actual_algorithm rows).2.2.2
    (proposition2_actual_algorithm rows).2.2.2⟩
  simp only [verificationInputs, List.length_cons, List.length_map, candidateBasis, hb]
  omega

/-- The classical query bill across checks of prefixes zero through the stopping prefix. -/
def verificationQueries {n : ℕ} (rows : List (Reg n)) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), (verificationInputs (rows.take j)).length

/-- The accumulated cost of Boolean elimination and back substitution, excluding layout
and oracle label comparisons. -/
def eliminationBitOps {n : ℕ} (rows : List (Reg n)) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), checkBitOps (rows.take j)

/-- The actual Simon trial word and the prefix checks give query, Hadamard, and Boolean
elimination bills through the stopping prefix, including all checks that failed. -/
theorem stopping_cost_le {n : ℕ} (R : Type) [Fintype R] [DecidableEq R]
    (rows : List (Reg n)) (k : ℕ) :
    k * QueryCount (actualSimonTrial (R := R) n) + verificationQueries rows k ≤
      k + (k + 1) * (n + 1) ∧
    k * GateCount (actualSimonTrial (R := R) n) = k * (2 * n) ∧
    eliminationBitOps rows k ≤
      (k + 1) * (k * (4 * n ^ 2 + 4 * n) + (n + n * (n * (2 + 5 * n)))) := by
  obtain ⟨-, hg, hq⟩ := actualSimonTrial_resources (R := R) n
  rw [hg, hq, mul_one]
  refine ⟨Nat.add_le_add_left ?_ _, rfl, ?_⟩
  · unfold verificationQueries
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), (n + 1) :=
        Finset.sum_le_sum fun j _ => (check_cost_le (rows.take j)).1
      _ = _ := by simp
  · unfold eliminationBitOps
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1),
          (k * (4 * n ^ 2 + 4 * n) + (n + n * (n * (2 + 5 * n)))) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (check_cost_le (rows.take j)).2.trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right _
            ((List.length_take_le j rows).trans hjk)) _)
      _ = _ := by simp

end Qatlib.Papers.ExactSimon97.CertifiedStopping
