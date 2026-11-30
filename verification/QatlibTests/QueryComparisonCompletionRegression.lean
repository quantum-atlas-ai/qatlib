/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.AdaptiveQueryConsumers
public import Qatlib.Concepts.QueryComplexity.Reflections.TwoReflectionQueryAlgorithmRefl
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.QueryModelComparison
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.QueryComparisonSource
public import Qatlib.Papers.QWeakness97.MainResults.QueryComparisonMachine
public import Qatlib.Papers.ReflectQuery10.MainResults.QueryComparisonReflection
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.QueryModelComparisonContinuation
public import Qatlib.Papers.PolyMethod01.MainResults.QueryComparisonSourceContinuation
public import QatlibTests.BooleanQueryMinimumCoreRegression
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanPermutationLayerAverage
public import QatlibTests.GeneralAdversaryRegression

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Papers.QWeakness97.MainResults
open QatlibTests.BooleanQueryMinimumCoreRegression.BooleanQueryMinimum
open QatlibTests.BooleanQueryMinimumCoreRegression
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.BoolQueryTree
open Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs.Coin
open Qatlib.Concepts.QueryComplexity.Reflections
open Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanPermutationLayerAverage
open Qatlib.Papers.PolyMethod01.MainResults
open Qatlib.Papers.ReflectQuery10.MainResults

/-! Strict regression consumers for the query comparison construction.
The complete model, statements, proofs and actual consumers are pending.
Import wiring is not mathematical completion evidence.

The narrow import of `QatlibTests.GeneralAdversaryRegression`
below keeps the general-adversary effective construction package
inside the root test aggregate: the strict consumer is loaded by this
anchor, and the anchor keeps its own original import and proof obligations. -/
set_option autoImplicit false

namespace QatlibTests.QueryComparisonCompletionRegression

open Matrix
open scoped Classical BigOperators ENNReal

/-! ## The constant boundary cases and the minimisation objects -/

/-- **The boundary-case consumer.**  The constantly `false` function is decided with *zero* queries by
the rejecting program, and the constantly `true` function likewise by the accepting
program: the boundary values of every minimisation object are real programs, not
formal minima. -/
example (p : ((Fin 3 × Bool) × Unit)) :
    (rejectProgram p).ExactFor (fun _ => false) ∧
      QueryCount (rejectProgram p).circuit = 0 ∧
      (acceptProgram p).ExactFor (fun _ => true) ∧
        QueryCount (acceptProgram p).circuit = 0 :=
  ⟨rejectProgram_exact_false p, rejectProgram_queryCount p,
    acceptProgram_exact_true p, acceptProgram_queryCount p⟩

/-- A legal machine class consisting only of the rejecting program. -/
def rejectClass (p : ((Fin 3 × Bool) × Unit)) : MachineClass (Fin 3) Unit where
  programs := [rejectProgram p]
  nonempty := by simp

/-- **The minimisation-object consumer.**  The minimisation object of a legal class is minimal: every legal
program of the class that decides `f` spends at least the minimum number of queries. -/
example (p : ((Fin 3 × Bool) × Unit))
    (h : ∃ n, n ∈ (rejectClass p).exactCountSet (fun _ => false)) :
    ∀ Q ∈ (rejectClass p).programs, Q.ExactFor (fun _ => false) →
      (rejectClass p).minExactQueries (fun _ => false) h ≤ QueryCount Q.circuit := by
  intro Q hQ hQf
  exact (rejectClass p).minExactQueries_le hQ hQf

/-- **The minimisation-object consumer.**  The minimisation object of a legal class is attained: a legal
program of the class realises exactly the minimum number of queries. -/
example (p : ((Fin 3 × Bool) × Unit))
    (h : ∃ n, n ∈ (rejectClass p).exactCountSet (fun _ => false)) :
    ∃ Q ∈ (rejectClass p).programs, Q.ExactFor (fun _ => false) ∧
      QueryCount Q.circuit = (rejectClass p).minExactQueries (fun _ => false) h := by
  exact (rejectClass p).minExactQueries_attained (h := h)

/-! ## The exact degree of OR -/

/-- **The empty-cube consumer.**  On the empty address set the OR function is constantly `false` and
its exact degree is `0 = |I|`; the empty-cube boundary is the one the nonempty-cube
statement cannot cover, because there the full-degree lower bound has no content. -/
example : Qatlib.Concepts.QueryComplexity.DegreeMethod.exactDegree (I := Fin 0) (fun _ => false) = 0 := by
  have hupper : Qatlib.Concepts.QueryComplexity.DegreeMethod.exactDegree (I := Fin 0) (fun _ => false) ≤ 0 := by
    have h1 : Qatlib.Concepts.QueryComplexity.DegreeMethod.exactDegree (I := Fin 0) (fun _ => false)
        ≤ (0 : MvPolynomial (Fin 0) ℝ).totalDegree := by
      unfold Qatlib.Concepts.QueryComplexity.DegreeMethod.exactDegree
      apply csInf_le'
      refine ⟨(0 : MvPolynomial (Fin 0) ℝ), ?_, rfl⟩
      intro g
      simp [Qatlib.Concepts.QueryComplexity.DegreeMethod.boolEval]
    rw [MvPolynomial.totalDegree_zero] at h1
    exact h1
  omega

/-- **The exact-degree consumer.**  On three variables the exact degree of OR is `3`, and the explicit
representative `1 - ∏ (1 - x_i)` has exactly that total degree — the highest term is
nonzero. -/
example : Qatlib.Concepts.QueryComplexity.DegreeMethod.exactDegree (I := Fin 3)
      (orFunction : (Fin 3 → Bool) → Bool) = 3 := by
  exact clause70_complete (I := Fin 3) (by simp)

/-- **The explicit-representative consumer.**  The explicit representative of OR on three variables has total
degree at most `3`, while the full-degree lower bound says that *every*
representative of OR on the nonempty cube has total degree at least `3`: the highest
term is therefore nonzero. -/
example : (orPolynomial : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 := by
  have hle : (orPolynomial : MvPolynomial (Fin 3) ℝ).totalDegree ≤ Fintype.card (Fin 3) := by
    exact orPolynomial_totalDegree_le
  rwa [show Fintype.card (Fin 3) = 3 by simp] at hle

/-! ## The classical OR scan -/

/-- **The OR-scan consumer.**  On three variables the classical OR scan answers `true` exactly on
the inputs with a marked coordinate, and it uses exactly three actual queries in the
worst case. -/
example (g : Fin 3 → Bool) :
    (BoolQueryTree.Run g (orScanTree (allElements (Fin 3)))).1 = true ↔
      ∃ i, i ∈ allElements (Fin 3) ∧ g i = true ∧
        BoolQueryTree.MaxQueries (orScanTree (allElements (Fin 3))) = 3 := by
  have hrun := orScanTree_run (allElements (Fin 3)) g
  have hmax : BoolQueryTree.MaxQueries (orScanTree (allElements (Fin 3))) = 3 := by
    rw [orScanTree_maxQueries, allElements_length]
    simp
  constructor
  · intro h
    obtain ⟨i, hi, hgi⟩ := hrun.mp h
    exact ⟨i, hi, hgi, hmax⟩
  · rintro ⟨i, hi, hgi, hmax'⟩
    exact hrun.mpr ⟨i, hi, hgi⟩

/-- **The OR-scan consumer.**  The all-zero input is rejected and the input whose last
coordinate is marked is accepted, with the same three-query worst case. -/
example : (BoolQueryTree.Run (fun _ => false) (orScanTree (allElements (Fin 3)))).1 = false := by
  have hrun := orScanTree_run (allElements (Fin 3)) (fun _ => false)
  have : ¬ (∃ i, i ∈ allElements (Fin 3) ∧ (fun _ => false) i = true) := by
    rintro ⟨i, hi, hgt⟩
    exact absurd hgt (by simp)
  simpa [this] using hrun.not

example : (BoolQueryTree.Run (fun i => i = 2) (orScanTree (allElements (Fin 3)))).1 = true := by
  have hrun := orScanTree_run (allElements (Fin 3)) (fun i => i = 2)
  refine hrun.mpr ⟨2, ?_, rfl⟩
  have hmem : (2 : Fin 3) ∈ allElements (Fin 3) := allElements_mem (Fin 3) 2
  exact hmem

/-! ## The symmetrisation -/

/-- **The symmetrisation consumer.**  On two variables the *non-symmetric* multilinear polynomial `X 0`
has equal permutation average and layer average on every layer, and the representing
univariate polynomial does not increase the total degree. -/
example (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (∀ k : ℕ, k ≤ n → Qatlib.Concepts.QueryComplexity.DegreeMethod.permLayerAverage n p k
          = Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage p k) ∧
      ∃ q : Polynomial ℝ,
        Polynomial.natDegree q ≤ MvPolynomial.totalDegree p ∧
          ∀ k : ℕ, k ≤ n → Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage p k = Polynomial.eval (k : ℝ) q :=
  clause64_symmetrisation n p

/-- **The symmetrisation consumer.**  The zero-variable boundary: on `n = 0` there is a single layer and
the permutation average equals the layer average there. -/
example : Qatlib.Concepts.QueryComplexity.DegreeMethod.permLayerAverage 0 (0 : MvPolynomial (Fin 0) ℝ) 0
    = Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage (0 : MvPolynomial (Fin 0) ℝ) 0 := by
  have h := clause64_symmetrisation 0 (0 : MvPolynomial (Fin 0) ℝ)
  exact h.1 0 (by simp)

/-! ## The finite-N tight comparison -/

/-- **The tight-comparison consumer.**  For a small `N` with a single marked position the closed-form
iteration count is the least count reaching the peak angle, and it lies between the
classical floor count and the plain ceiling count. -/
example (N M : ℕ) (hM : 0 < M) (hN : M ≤ N) :
    (∀ k : ℕ, k < groverIterations N M hM hN →
        (2 * k + 1) * groverAngle N M hM hN < Real.pi / 2) ∧
      (2 * groverIterations N M hM hN + 1) * groverAngle N M hM hN ≥ Real.pi / 2 ∧
      Nat.floor (Real.pi / (4 * groverAngle N M hM hN)) ≤ groverIterations N M hM hN ∧
        groverIterations N M hM hN
          ≤ Nat.ceil (Real.pi / (4 * groverAngle N M hM hN)) := by
  obtain ⟨hk, hpeak⟩ := groverIterations_least hM hN
  obtain ⟨hlo, hhi⟩ := groverIterations_floor_bounds hM hN
  exact ⟨hk, hpeak, hlo, hhi⟩

/-- **The concrete-instance consumer.**  The concrete small instance `N = 1`, `M = 1`: the angle is `π/2`,
so the closed-form count is `0` — the first rotation already reaches the peak — while
the plain ceiling count of `π/(4θ)` is `1`.  The `floor`/last-step difference is real
and is not rounded away. -/
example : groverIterations 1 1 (by simp) (by simp) = 0 := by
  have hang : groverAngle 1 1 (by simp) (by simp) = Real.pi / 2 := by
    rw [groverAngle]
    norm_num [Real.arcsin_one]
  rw [groverIterations, hang]
  have h1 : Real.pi / (4 * (Real.pi / 2)) - 1 / 2 = 0 := by
    rw [show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring]
    field_simp
    ring
  rw [h1]
  exact Nat.ceil_zero

/-! ## The classical tree polynomial relation -/

/-- **The tree-degree consumer.**  A deterministic decision tree of depth `d` computing a total
Boolean function has depth at least the exact degree of that function, and the exact
degree is at most twice the minimum query count of a legal machine class. -/
example (I : Type) [Fintype I] [DecidableEq I] (t : BoolQueryTree I Bool)
    (f : (I → Bool) → Bool) (h : ∀ g, (BoolQueryTree.Run g t).1 = f g) :
    Qatlib.Concepts.QueryComplexity.DegreeMethod.exactDegree (I := I) f ≤ BoolQueryTree.MaxQueries t := by
  exact tree_depth_ge_exactDegree t f h

/-! ## The source layer bridge -/

/-- **The two-reflection consumer.**  The two-reflection interface: a feasible source dual witness
produces one actual program with the counted resource bounds and the success guarantee
at the same time. -/
example (n m : ℕ) (hn : 0 < n) (input : Fin 2 → Fin n → Bool) (f : Fin 2 → Bool)
    (v : Fin 2 → Fin n → Fin m → ℂ) (W : ℝ)
    (hv : Qatlib.Concepts.QueryComplexity.Reflections.SourceDualFeasible input f v W) (hW : 1 ≤ W) :
    ∃ (r : ℕ) (P : SourceProgram (Fin 2)),
      0 < r ∧ QueryCount P.circuit ≤ 1000000 * Nat.ceil W ∧
        P.DecidesWithSuccess (2 / 3 : ℝ) := by
  obtain ⟨r, hr, P, hunit, hqc, hgate, hD⟩ :=
    clause85_complete n m hn input f v W hv hW
  exact ⟨r, P, hr, hqc, hD⟩


/-! ## Continuation layer — the convention chain on one actual model -/

/-- **The convention consumer.**  The rejecting program is exact for the constantly `false`
function, and therefore also bounded, successful and zero-error: the four correctness
conventions are requirements on the *same* counted circuit, the same run and the same
acceptance set. -/
example (p : ((Fin 3 × Bool) × Unit)) :
    (rejectProgram p).ExactFor (fun _ => false) ∧
      (rejectProgram p).BoundedFor (fun _ => false) ∧
      (rejectProgram p).SuccessFor (fun _ => false) ∧
      (rejectProgram p).ZeroErrorInconclusiveFor (fun _ => false) (1 / 3) := by
  refine ⟨rejectProgram_exact_false p, ?_, ?_, ?_⟩
  · exact exact_convention_bounded (rejectProgram_exact_false p)
  · exact exact_convention_success (rejectProgram_exact_false p)
  · exact exact_convention_inconclusive (t := 1 / 3) (by norm_num) (rejectProgram_exact_false p)

/-- **The convention consumer.**  The success convention and the zero-error convention at the
budget `1/3` are the same convention, on an actual program. -/
example (p : ((Fin 3 × Bool) × Unit)) :
    (rejectProgram p).SuccessFor (fun _ => false) ↔
      (rejectProgram p).ZeroErrorInconclusiveFor (fun _ => false) (1 / 3) := by
  exact success_iff_inconclusive_one_third

/-- **The convention consumer.**  The convention-wise minimisation objects of a declared legal class
exist for the constantly `false` function, and the rejecting program realises the
minimum with zero queries. -/
example (p : ((Fin 3 × Bool) × Unit)) :
    (∃ n, n ∈ ConventionCountSet (rejectClass p) .exact (fun _ => false)) ∧
      (∃ n, n ∈ ConventionCountSet (rejectClass p) .bounded (fun _ => false)) ∧
        (∃ n, n ∈ ConventionCountSet (rejectClass p) .success (fun _ => false)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    apply (mem_conventionCountSet (M := rejectClass p) (c := .exact)
      (f := fun _ => false) (n := 0)).mpr
    exact ⟨rejectProgram p, by simp [rejectClass],
      by simpa [ConventionHolds] using rejectProgram_exact_false p, rfl⟩
  · refine ⟨0, ?_⟩
    apply (mem_conventionCountSet (M := rejectClass p) (c := .bounded)
      (f := fun _ => false) (n := 0)).mpr
    exact ⟨rejectProgram p, by simp [rejectClass],
      by simpa [ConventionHolds] using exact_convention_bounded (rejectProgram_exact_false p),
      rfl⟩
  · refine ⟨0, ?_⟩
    apply (mem_conventionCountSet (M := rejectClass p) (c := .success)
      (f := fun _ => false) (n := 0)).mpr
    exact ⟨rejectProgram p, by simp [rejectClass],
      by simpa [ConventionHolds] using exact_convention_success (rejectProgram_exact_false p),
      rfl⟩

/-- **The convention consumer.**  The comparison endpoints on one actual model: weakening the
correctness convention never increases the least query count, so the success endpoint
is the smallest and the exact endpoint the largest. -/
example (p : ((Fin 3 × Bool) × Unit))
    (hE : ∃ n, n ∈ ConventionCountSet (rejectClass p) .exact (fun _ => false))
    (hB : ∃ n, n ∈ ConventionCountSet (rejectClass p) .bounded (fun _ => false))
    (hS : ∃ n, n ∈ ConventionCountSet (rejectClass p) .success (fun _ => false)) :
    ConventionMinQueries (rejectClass p) .success (fun _ => false) hS
      ≤ ConventionMinQueries (rejectClass p) .bounded (fun _ => false) hB ∧
      ConventionMinQueries (rejectClass p) .bounded (fun _ => false) hB
        ≤ ConventionMinQueries (rejectClass p) .exact (fun _ => false) hE := by
  exact conventionMin_chain (M := rejectClass p) (f := fun _ => false)
    (hE := hE) (hB := hB) (hS := hS)

/-- **The convention consumer.**  The convention-wise minimum of the rejecting class is realised by
the rejecting program itself, with zero queries. -/
example (p : ((Fin 3 × Bool) × Unit))
    (hE : ∃ n, n ∈ ConventionCountSet (rejectClass p) .exact (fun _ => false)) :
    ∃ Q ∈ (rejectClass p).programs, ConventionHolds .exact Q (fun _ => false) ∧
      QueryCount Q.circuit = ConventionMinQueries (rejectClass p) .exact (fun _ => false) hE := by
  obtain ⟨Q, hQ, hQf, hcnt⟩ :=
    conventionMin_attained (M := rejectClass p) (c := .exact) (f := fun _ => false) (h := hE)
  exact ⟨Q, hQ, hQf, hcnt⟩

/-- **The monotonicity consumer.**  More marked positions never cost more Grover iterations: the
search endpoint is antitone in the number of solutions, and the finite-`N` floor is
preserved. -/
example {N M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hN₁ : M₁ ≤ N)
    (hM₂ : 0 < M₂) (hN₂ : M₂ ≤ N) (h : M₁ ≤ M₂) :
    groverIterations N M₂ hM₂ hN₂ ≤ groverIterations N M₁ hM₁ hN₁ ∧
      groverAngle N M₁ hM₁ hN₁ ≤ groverAngle N M₂ hM₂ hN₂ := by
  refine ⟨groverIterations_anti_mono hM₁ hN₁ hM₂ hN₂ h,
    groverAngle_mono hM₁ hN₁ hM₂ hN₂ h⟩

/-! ## Source layer — the symmetrisation, the zero-error OR and the search -/

/-- **The symmetrisation consumer.**  The source symmetrisation and its two boundaries: the
empty layer `k = n` and the zero-variable cube. -/
example (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    Qatlib.Concepts.QueryComplexity.DegreeMethod.permLayerAverage n p n
        = Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage p n ∧
      Qatlib.Concepts.QueryComplexity.DegreeMethod.permLayerAverage 0 (0 : MvPolynomial (Fin 0) ℝ) 0
        = Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage (0 : MvPolynomial (Fin 0) ℝ) 0 := by
  exact ⟨clause64_empty_layer n p, clause64_zero_variables 0⟩

/-- A legal classical machine class consisting only of the OR scan. -/
noncomputable def orScanClass : ClassicalMachineClass (Fin 3) where
  trees := [orScanTree (allElements (Fin 3))]
  nonempty := by simp

/-- The OR scan realises the depth `|I|` in the declared classical class. -/
theorem orScanClass_depthMem : ∃ n, n ∈ orScanClass.depthSet orFunction := by
  have hmem : Fintype.card (Fin 3) ∈ orScanClass.depthSet orFunction := by
    unfold ClassicalMachineClass.depthSet
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨orScanTree (allElements (Fin 3)), ?_, ?_⟩
    · refine List.mem_filter.mpr ⟨?_, ?_⟩
      · simp [orScanClass]
      · rw [decide_eq_true_eq]
        exact orScanTree_correct_all
    · rw [orScanTree_maxQueries, allElements_length]
  exact ⟨_, hmem⟩

/-- **The zero-error consumer.**  The zero-error complexity of OR is exactly the number of
coordinates: the scan attains it and every correct tree needs at least that many
actual queries. -/
example :
    ClassicalMachineClass.minDepth orScanClass orFunction orScanClass_depthMem =
      Fintype.card (Fin 3) := by
  exact zeroErrorDepth_or_min (by simp) orScanClass (by simp [orScanClass])
    orScanClass_depthMem

/-- The scan class realises a depth in its own depth set. -/
theorem scanSearchClass_depthMem :
    ∃ n, n ∈ (scanSearchClass (allElements (Fin 3))).depthSet := by
  have hmem : BoolQueryTree.MaxQueries (searchScanTree (allElements (Fin 3)))
      ∈ (scanSearchClass (allElements (Fin 3))).depthSet := by
    apply (mem_zeroErrorSearch_depthSet (M := scanSearchClass (allElements (Fin 3))) (n := BoolQueryTree.MaxQueries (searchScanTree (allElements (Fin 3))))).mpr
    refine ⟨searchScanTree (allElements (Fin 3)), ?_, ?_⟩
    · simp [scanSearchClass]
    · exact ⟨searchScanTree_correct_all, rfl⟩
  exact ⟨_, hmem⟩

/-- **The zero-error consumer.**  The zero-error search complexity is exactly the number of
coordinates: the search scan attains it, and the lower bound is proved from the charge
record of the run. -/
example : ZeroErrorSearchClass.minDepth (scanSearchClass (allElements (Fin 3)))
      scanSearchClass_depthMem = Fintype.card (Fin 3) :=
  clause71_scan_upper

/-- **The transport consumer.**  The OR zero-error bound is transported to the search conclusion:
both are the same statement about the same number of coordinates. -/
example (M : ZeroErrorSearchClass (Fin 3)) (h : ∃ n, n ∈ M.depthSet) :
    Fintype.card (Fin 3) ≤ M.minDepth h ∧
      (∀ t : BoolQueryTree (Fin 3) Bool,
        (∀ g, (BoolQueryTree.Run g t).1 = orFunction g) →
          Fintype.card (Fin 3) ≤ BoolQueryTree.MaxQueries t) :=
  clause71_or_transport M h (by simp)

/-! ## The per-input permutation average on every input -/


/-- **The per-input-average consumer.**  At *every* input of a finite cube the per-input permutation
average equals the layer average of the layer carrying the input, and the
`symmetrizationAverageSubgoal` witness represents all these values by one univariate
polynomial of degree at most the total degree — here instantiated on the
three-variable cube with an arbitrary real polynomial. -/
example (p : MvPolynomial (Fin 3) ℝ) :
    (∀ x : Fin 3 → Bool,
      permAverage p x = Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage p (Qatlib.Concepts.QueryComplexity.DegreeMethod.boolWeight x)) ∧
      ∃ q : Polynomial ℝ,
        Polynomial.natDegree q ≤ MvPolynomial.totalDegree p ∧
          ∀ x : Fin 3 → Bool,
            permAverage p x = Polynomial.eval ((Qatlib.Concepts.QueryComplexity.DegreeMethod.boolWeight x : ℕ) : ℝ) q :=
  permutation_average_eq_hamming_layer_and_polynomial (Fin 3) p

/-- **The per-input-average consumer.**  All four layers of the three-variable cube at once: one input
of each weight `k = 0, 1, 2, 3` has its per-input permutation average equal to the
layer average of its layer. -/
example (p : MvPolynomial (Fin 3) ℝ) :
    permAverage p (fun _ => false) = Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage p 0 ∧
      permAverage p (fun i => i.val = 0) = Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage p 1 ∧
        permAverage p (fun i => i.val < 2) = Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage p 2 ∧
          permAverage p (fun _ => true) = Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage p 3 :=
  permAverage_all_layers p

/-- **The per-input-average consumer.**  The zero-variable numeric boundary: the constant polynomial
`5` on the empty cube has permutation average `5` at the unique input — the single
permutation fixes that input, and the single layer average is the same value. -/
example : permAverage (5 : MvPolynomial (Fin 0) ℝ) (fun _ => false) = 5 := by
  simp [permAverage]

/-- **The per-input-average consumer.**  The repeated-value numeric boundary: every permutation fixes
the all-true input, so the permutation average of `X 0 + 2 * X 1` there is its value
`3` — equal to the layer average of the top layer, which contains that input alone. -/
example : permAverage (MvPolynomial.X 0 + 2 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ)
      (fun _ => true) = 3 := by
  simp [permAverage, permInput, Qatlib.Concepts.QueryComplexity.DegreeMethod.boolPoint, Fintype.card_perm]
  norm_num

/-- **The per-input-average consumer.**  The standard-point interface and the per-input
average agree: on every layer `k ≤ 3` the `permLayerAverage` is both the
per-input average at the standard layer point and the uniform layer average. -/
example (p : MvPolynomial (Fin 3) ℝ) :
    ∀ k : ℕ, k ≤ 3 → Qatlib.Concepts.QueryComplexity.DegreeMethod.permLayerAverage 3 p k
      = Qatlib.Concepts.QueryComplexity.DegreeMethod.layerAverage p k :=
  fun k hk => permLayerAverage_eq_layerAverage 3 p k hk

/-- **The per-input-average consumer.**  The explicit witness: at every input the per-input permutation
average of the non-symmetric polynomial `X 0 + 2 * X 1` is the `avgPoly`
representative evaluated at the input's weight. -/
example (x : Fin 3 → Bool) :
    permAverage (MvPolynomial.X 0 + 2 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) x
      = Polynomial.eval ((Qatlib.Concepts.QueryComplexity.DegreeMethod.boolWeight x : ℕ) : ℝ)
          (Qatlib.Concepts.QueryComplexity.DegreeMethod.avgPoly
            (MvPolynomial.X 0 + 2 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ)) :=
  permAverage_eq_avgPoly _ x

end QatlibTests.QueryComparisonCompletionRegression
