/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Learning.LearningAccess.InputModels.SampleQueryLedger
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.PhaseExistence.SparseAccessConstruction
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-!
# Coherent indexed learning access

An indexed oracle has a specified clean-input column in each unitary block.
The column fixes the phase relative to all other indices, which matters for
superposed data access in [RebentrostMohseniLloyd2014], Section II, and the
centroid calculation in [Tang2021], Theorem 2. Adjoint and controlled matrices
have semantic meanings on the entire workspace. The existence of those matrices
as mathematical objects leaves their implementation costs in the access ledger.
Classical sample/query descriptions and quantum state preparations are distinct outputs.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator ComplexConjugate
open Matrix
open Qatlib.Foundations.PureStateMath (ApplyGate)
open Qatlib.Concepts.QsvtCore.PhaseExistence (blockDiagFirst blockDiagFirst_unitary)

namespace Qatlib.Concepts.LearningAccess.InputModels

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Normalize a Euclidean vector using its original norm and chosen coordinate phases. -/
def amplitudeState (x : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  ((‖x‖ : ℂ)⁻¹) • x

/-- The amplitude vector of nonzero data is a Euclidean unit vector. -/
theorem norm_amplitude_state (x : EuclideanSpace ℂ I) (hx : x ≠ 0) :
    ‖amplitudeState x‖ = 1 := by
  rw [amplitudeState, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The norm and phase-specified state together reconstruct the original vector. -/
theorem smul_amplitude_state (x : EuclideanSpace ℂ I) :
    (‖x‖ : ℂ) • amplitudeState x = x := by
  by_cases hx : x = 0
  · simp [hx, amplitudeState]
  · rw [amplitudeState, smul_smul, mul_inv_cancel₀, one_smul]
    exact_mod_cast norm_ne_zero_iff.mpr hx

/-- A unitary whose column at the clean address prepares a specified amplitude vector. -/
structure StatePreparation [DecidableEq I] (blank : I) (state : EuclideanSpace ℂ I) where
  gate : Matrix I I ℂ
  unitary : gate ∈ Matrix.unitaryGroup I ℂ
  column_eq : ∀ i, gate i blank = state i

/-- The actual output on the clean basis column, in the Euclidean state space. -/
def StatePreparation.preparedState [DecidableEq I] {blank : I} {state : EuclideanSpace ℂ I}
    (p : StatePreparation blank state) : EuclideanSpace ℂ I :=
  (WithLp.equiv 2 _).symm fun i => p.gate i blank

/-- Reading the clean column yields the promised vector with its exact phase. -/
theorem prepared_state_eq [DecidableEq I] {blank : I} {state : EuclideanSpace ℂ I}
    (p : StatePreparation blank state) : p.preparedState = state := by
  exact PiLp.ext p.column_eq

/-- Each row has a nonzero norm and a preparer that fixes its actual normalized phases. -/
structure IndexedPreparation [DecidableEq J] (blank : J) (data : I → EuclideanSpace ℂ J) where
  nonzero : ∀ i, data i ≠ 0
  row : ∀ i, StatePreparation blank (amplitudeState (data i))

/-- The indexed oracle acts on an index register and a data register together. -/
def IndexedPreparation.oracle [DecidableEq J] {blank : J} {data : I → EuclideanSpace ℂ J}
    (p : IndexedPreparation blank data) : Matrix (I × J) (I × J) ℂ :=
  blockDiagFirst fun i => (p.row i).gate

/-- The block diagonal indexed oracle is unitary on the full workspace. -/
theorem indexed_oracle_unitary [DecidableEq I] [DecidableEq J]
    {blank : J} {data : I → EuclideanSpace ℂ J}
    (p : IndexedPreparation blank data) :
    p.oracle ∈ Matrix.unitaryGroup (I × J) ℂ :=
  blockDiagFirst_unitary _ fun i => (p.row i).unitary

/-- A block-diagonal oracle acts on each control slice, including superposed inputs. -/
private theorem block_apply {A B : Type*} [Fintype A] [Fintype B]
    (blocks : A → Matrix B B ℂ) (x : A × B → ℂ) (a : A) (b : B) :
    ApplyGate (blockDiagFirst blocks) x (a, b) =
      ApplyGate (blocks a) (fun j => x (a, j)) b := by
  classical
  simp only [ApplyGate, Matrix.mulVec, dotProduct, blockDiagFirst, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- On an arbitrary superposition of indices and a clean data register, every output
amplitude contains the same input coefficient multiplied by the designated row amplitude. -/
theorem indexed_oracle_clean [DecidableEq J] {blank : J} {data : I → EuclideanSpace ℂ J}
    (p : IndexedPreparation blank data) (c : I → ℂ) (i : I) (j : J) :
    ApplyGate p.oracle (fun k => if k.2 = blank then c k.1 else 0) (i, j) =
      c i * amplitudeState (data i) j := by
  rw [IndexedPreparation.oracle, block_apply]
  simp [ApplyGate, Matrix.mulVec, dotProduct, (p.row i).column_eq, mul_comm]

/-- An additional control bit selects either the indexed oracle or the identity. -/
def controlledOracle {K : Type*} [DecidableEq K] (U : Matrix K K ℂ) :
    Matrix (Bool × K) (Bool × K) ℂ :=
  blockDiagFirst fun bit => if bit then U else 1

/-- The control construction is unitary whenever its active branch is unitary. -/
theorem controlled_oracle_unitary {K : Type*} [Fintype K] [DecidableEq K]
    (U : Matrix K K ℂ) (hU : U ∈ Matrix.unitaryGroup K ℂ) :
    controlledOracle U ∈ Matrix.unitaryGroup (Bool × K) ℂ := by
  refine blockDiagFirst_unitary _ ?_
  intro bit
  cases bit
  · exact (Matrix.unitaryGroup K ℂ).one_mem
  · exact hU

/-- The active control slice sees the oracle, and the inactive slice remains unchanged. -/
theorem controlled_oracle_apply {K : Type*} [Fintype K] [DecidableEq K]
    (U : Matrix K K ℂ) (x : Bool × K → ℂ) (bit : Bool) (k : K) :
    ApplyGate (controlledOracle U) x (bit, k) =
      if bit then ApplyGate U (fun j => x (true, j)) k else x (false, k) := by
  rw [controlledOracle, block_apply]
  cases bit <;> simp [Qatlib.Foundations.PureStateMath.applyGate_one]

/-- Adjoint access uncomputes a unitary on every input, including its controlled version. -/
theorem adjoint_uncomputes {K : Type*} [Fintype K] [DecidableEq K]
    (U : Matrix K K ℂ) (hU : U ∈ Matrix.unitaryGroup K ℂ) (x : K → ℂ) :
    ApplyGate Uᴴ (ApplyGate U x) = x := by
  have h : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [← Qatlib.Foundations.PureStateMath.applyGate_mul, h,
    Qatlib.Foundations.PureStateMath.applyGate_one]

/-- An operator-norm oracle error gives a single uniform bound on Euclidean output errors
for every input, including coherent index superpositions. -/
theorem oracle_error_uniform {K : Type*} [Fintype K] [DecidableEq K]
    (U V : Matrix K K ℂ) (ε : ℝ) (h : ‖U - V‖ ≤ ε) :
    ∀ x : EuclideanSpace ℂ K,
      ‖Matrix.toEuclideanCLM (n := K) (𝕜 := ℂ) U x -
        Matrix.toEuclideanCLM (n := K) (𝕜 := ℂ) V x‖ ≤ ε * ‖x‖ := by
  intro x
  rw [← _root_.sub_apply, ← map_sub (Matrix.toEuclideanCLM (n := K) (𝕜 := ℂ))]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (by rwa [Matrix.l2_opNorm_toEuclideanCLM]) (norm_nonneg x))

/-- Before normalization, the centroid reference assigns the query norm to the clean query
label and the negative row norms divided by the square root of the row count to the data
labels. The boolean register distinguishes the query branch from the data branch. -/
def centroidReferenceVector [DecidableEq I] (rowBlank : I) (query : EuclideanSpace ℂ J)
    (data : I → EuclideanSpace ℂ J) : EuclideanSpace ℂ (Bool × I) :=
  (WithLp.equiv 2 _).symm fun (bit, i) =>
    if bit then -(‖data i‖ : ℂ) / (Real.sqrt (Fintype.card I) : ℂ)
    else if i = rowBlank then (‖query‖ : ℂ) else 0

/-- A nonzero query ensures that the centroid interference reference is a unit vector. -/
theorem norm_centroid_reference [DecidableEq I] (rowBlank : I) (query : EuclideanSpace ℂ J)
    (data : I → EuclideanSpace ℂ J) (hq : query ≠ 0) :
    ‖amplitudeState (centroidReferenceVector rowBlank query data)‖ = 1 := by
  apply norm_amplitude_state
  intro h
  have hcoord := congrArg (fun x : EuclideanSpace ℂ (Bool × I) => x (false, rowBlank)) h
  have hz : (‖query‖ : ℂ) = 0 := by
    simpa [centroidReferenceVector, WithLp.equiv_symm_apply, PiLp.toLp_apply] using hcoord
  exact norm_ne_zero_iff.mpr hq (by exact_mod_cast hz)

/-- Centroid access includes the query, row, row-norm, and additional interference preparations.
Norm access and per-operation charges accompany these supplied unitaries. -/
structure CentroidAccess [DecidableEq I] [DecidableEq J]
    (rowBlank : I) (dataBlank : J) (query : EuclideanSpace ℂ J)
    (data : I → EuclideanSpace ℂ J) where
  queryNonzero : query ≠ 0
  queryNorm : NormAccess query
  queryState : StatePreparation dataBlank (amplitudeState query)
  rows : IndexedPreparation dataBlank data
  rowNorms : ∀ i, NormAccess (data i)
  rowWeights : StatePreparation rowBlank (amplitudeState (rowNormVector data))
  phiState : StatePreparation (false, rowBlank)
    (amplitudeState (centroidReferenceVector rowBlank query data))
  ledger : AccessLedger

/-- A quantum output provides a normalized-state preparer. A classical output provides
sample/query access at the original scale. Either representation carries its own charges. -/
inductive LearningOutput [DecidableEq I] (blank : I) (x : EuclideanSpace ℂ I)
  | quantum (nonzero : x ≠ 0) (preparer : StatePreparation blank (amplitudeState x))
      (ledger : AccessLedger)
  | classicalSQ (access : SampleQueryAccess x) (ledger : AccessLedger)

end Qatlib.Concepts.LearningAccess.InputModels
