/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Classical learning access and resource accounting

Exact sample/query access to a nonzero complex Euclidean vector comprises entry and norm
queries and a distribution for each finite batch of independent length-square draws.
Matrix access uses a row-norm vector and conditional access to positive-mass rows.
The laws specify the statistical interface in [Tang2021], Section 2. They require a
separately supplied implementation and resource accounting.

The ledger separates initialization from calls and counts storage for the resident
representations and workspace. The dense layout counts payload cells of padded binary trees
in an implicit array layout, with one word per exact coefficient or mass. Word precision and
the physical costs of the underlying memory and randomness are separate parameters.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal

namespace Qatlib.Concepts.LearningAccess.InputModels

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Entry queries return the coefficients of the original vector. -/
structure EntryAccess (x : EuclideanSpace ℂ I) where
  query : I → ℂ
  query_eq : ∀ i, query i = x i

-- The constructor proofs already force the two query results to be equal.
-- Provide the injectivity lemmas explicitly without a redundant simp rule.
set_option genInjectivity false in
/-- A norm query returns the Euclidean norm at the original scale. -/
structure NormAccess (x : EuclideanSpace ℂ I) where
  queryNorm : ℝ
  queryNorm_eq : queryNorm = ‖x‖

/-- Equal norm access values have equal query results. -/
theorem NormAccess.mk.inj {x : EuclideanSpace ℂ I}
    {queryNorm : ℝ} {queryNorm_eq : queryNorm = ‖x‖}
    {queryNorm' : ℝ} {queryNorm_eq' : queryNorm' = ‖x‖}
    (h : NormAccess.mk queryNorm queryNorm_eq = NormAccess.mk queryNorm' queryNorm_eq') :
    queryNorm = queryNorm' :=
  congrArg NormAccess.queryNorm h

/-- Equality of norm access values is equality of their query results. -/
theorem NormAccess.mk.injEq {x : EuclideanSpace ℂ I}
    (queryNorm : ℝ) (queryNorm_eq : queryNorm = ‖x‖)
    (queryNorm' : ℝ) (queryNorm_eq' : queryNorm' = ‖x‖) :
    (NormAccess.mk queryNorm queryNorm_eq = NormAccess.mk queryNorm' queryNorm_eq') =
      (queryNorm = queryNorm') := by
  apply propext
  constructor
  · exact NormAccess.mk.inj
  · rintro rfl
    rfl

/-- Probability of one length-square draw from a vector with positive Euclidean norm. -/
noncomputable def lengthSquareMass (x : EuclideanSpace ℂ I) (i : I) : ℝ≥0∞ :=
  ENNReal.ofReal (‖x i‖ ^ 2 / ‖x‖ ^ 2)

/-- A nonzero vector has total length-square mass one. -/
theorem sum_length_square_mass (x : EuclideanSpace ℂ I) (hx : x ≠ 0) :
    ∑ i, lengthSquareMass x i = 1 := by
  unfold lengthSquareMass
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_div,
    ← EuclideanSpace.norm_sq_eq, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)),
    ENNReal.ofReal_one]

/-- A batch drawn from the product law has mutually independent coordinates. -/
noncomputable def independentSamples (x : EuclideanSpace ℂ I) (hx : x ≠ 0) (n : ℕ) :
    PMF (Fin n → I) :=
  PMF.ofFintype (fun draws => ∏ k, lengthSquareMass x (draws k)) (by
    classical
    rw [← Fintype.prod_sum]
    simp [sum_length_square_mass x hx])

/-- Exact classical sample/query access, including the joint law rather than only the
one-coordinate marginals. -/
structure SampleQueryAccess (x : EuclideanSpace ℂ I) extends EntryAccess x, NormAccess x where
  nonzero : x ≠ 0
  sample : (n : ℕ) → PMF (Fin n → I)
  sample_eq : ∀ n draws, sample n draws = ∏ k, lengthSquareMass x (draws k)

/-- The abstract exact law and coordinate queries witness consistency of the classical interface. -/
noncomputable def exactSampleQuery (x : EuclideanSpace ℂ I) (hx : x ≠ 0) :
    SampleQueryAccess x where
  query := fun i => x i
  query_eq := fun _ => rfl
  queryNorm := ‖x‖
  queryNorm_eq := rfl
  nonzero := hx
  sample := independentSamples x hx
  sample_eq := fun _ _ => rfl

/-- A relative squared-norm oracle keeps its multiplicative tolerance explicit. -/
structure RelativeSquaredNormAccess (x : EuclideanSpace ℂ I) (ν : ℝ) where
  estimate : ℝ
  lower : (1 - ν) * ‖x‖ ^ 2 ≤ estimate
  upper : estimate ≤ (1 + ν) * ‖x‖ ^ 2

/-- The vector of row norms that supplies the marginal for matrix sampling. -/
noncomputable def rowNormVector (A : I → EuclideanSpace ℂ J) : EuclideanSpace ℂ I :=
  (WithLp.equiv 2 _).symm (fun i => (‖A i‖ : ℂ))

/-- Matrix SQ exposes entries, the row-norm vector, and conditional samples from nonzero rows. -/
structure MatrixSampleQueryAccess (A : I → EuclideanSpace ℂ J) where
  entry : ∀ i, EntryAccess (A i)
  rowWeights : SampleQueryAccess (rowNormVector A)
  row : ∀ i, A i ≠ 0 → SampleQueryAccess (A i)

/-- A matrix with a nonzero row admits the abstract hierarchical SQ interface, even if
other rows have zero mass. -/
noncomputable def exactMatrixSampleQuery (A : I → EuclideanSpace ℂ J)
    (hA : ∃ i, A i ≠ 0) : MatrixSampleQueryAccess A where
  entry i := ⟨fun j => A i j, fun _ => rfl⟩
  rowWeights := exactSampleQuery _ (by
    obtain ⟨i, hi⟩ := hA
    intro h
    have hc : (‖A i‖ : ℂ) = 0 :=
      congrArg (fun v : EuclideanSpace ℂ I => v i) h
    exact norm_ne_zero_iff.mpr hi (by exact_mod_cast hc))
  row i hi := exactSampleQuery (A i) hi

/-- Drawing a row and then a column gives the squared entry divided by the squared Frobenius
norm. A zero row has mass zero and needs no conditional sampler. -/
theorem hierarchical_length_square_mass (A : I → EuclideanSpace ℂ J)
    (i : I) (j : J) :
    lengthSquareMass (rowNormVector A) i * lengthSquareMass (A i) j =
      ENNReal.ofReal (‖A i j‖ ^ 2 / ‖rowNormVector A‖ ^ 2) := by
  rw [lengthSquareMass, lengthSquareMass, ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (‖(‖A i‖ : ℂ)‖ ^ 2 / ‖rowNormVector A‖ ^ 2 *
    (‖A i j‖ ^ 2 / ‖A i‖ ^ 2)) = _
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  by_cases h : A i = 0
  · simp [h]
  congr 1
  have hnorm : ‖A i‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  rw [div_mul_div_comm, mul_comm (‖A i‖ ^ 2), mul_div_mul_right _ _ hnorm]

/-- Primitives with distinct call charges. Output readout includes any conversion to an
explicit classical result. -/
inductive AccessCall
  | entry | draw | norm | prepare | inverse | controlled | controlledInverse | phi | readout
  deriving DecidableEq

/-- Time charges and peak simultaneously resident storage, in consistent units within each
category. The caller supplies charges for the selected implementation. -/
structure AccessLedger where
  loadTime : ℕ
  treeBuildTime : ℕ
  callTime : AccessCall → ℕ
  rawWords : ℕ
  treeWords : ℕ
  oracleWords : ℕ
  workspaceWords : ℕ
  outputWords : ℕ

/-- Total time for one initialization followed by the specified call schedule. -/
def AccessLedger.totalTime (ledger : AccessLedger) (calls : List AccessCall) : ℕ :=
  ledger.loadTime + ledger.treeBuildTime + (calls.map ledger.callTime).sum

/-- Total storage across all simultaneously resident, separately charged components. -/
def AccessLedger.totalWords (ledger : AccessLedger) : ℕ :=
  ledger.rawWords + ledger.treeWords + ledger.oracleWords + ledger.workspaceWords +
    ledger.outputWords

/-- A shared setup is paid once when a second schedule reuses the loaded representation. -/
theorem total_time_append (ledger : AccessLedger) (a b : List AccessCall) :
    ledger.totalTime (a ++ b) = ledger.totalTime a + (b.map ledger.callTime).sum := by
  simp [AccessLedger.totalTime, Nat.add_assoc]

/-- A complete binary tree of depth `d` stores one payload at each leaf and internal node. -/
def denseTreeWords (d : ℕ) : ℕ := 2 * 2 ^ d - 1

/-- The dense tree layout stores both child trees and their parent cache. -/
theorem dense_tree_words_succ (d : ℕ) :
    denseTreeWords (d + 1) = denseTreeWords d + denseTreeWords d + 1 := by
  have hp : 0 < (2 : ℕ) ^ d := by positivity
  unfold denseTreeWords
  rw [pow_succ]
  omega

/-- A dense matrix layout holds one tree per padded row and a separate tree of row masses.
The first component counts input entries loaded and the second counts resident tree words. -/
def denseMatrixLayout (rowDepth colDepth : ℕ) : ℕ × ℕ :=
  (2 ^ rowDepth * 2 ^ colDepth, 2 ^ rowDepth * denseTreeWords colDepth +
    denseTreeWords rowDepth)

end Qatlib.Concepts.LearningAccess.InputModels
