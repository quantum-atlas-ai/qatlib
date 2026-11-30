/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.RandCompile.ChannelBudget.Lchs
public import Qatlib.Concepts.RandCompile.ChannelBudget.LchsRefined
public import Mathlib.Tactic.NormNum

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LchsSimulation.KTrapezoid
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.TimeTrapezoid
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.TimeOrdered
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.TaylorEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.RandCompile.ChannelBudget.LchsRefined

/-!
# Strict regression anchor for the LCHS construction

This anchor is the strict consumer of the loaded two-direction trapezoidal
construction of arXiv:2303.01029v2.

It runs the construction on a **real** instance — a two-dimensional data
register, a concrete `k`-trapezoid grid, a concrete insertion-time trapezoidal
grid, a concrete source field, a concrete input unitary and concrete source
preparation unitaries — and checks the actual outputs and the actual costs:

* the loaded program realises the analytic two-direction trapezoidal discrete
  sum (`kTrapSum` plus `inh2dTrapSourceSum`) as *one* vector, on the concrete
  instance;
* the compiled word on the loaded family is a unitary circuit and its slot
  counts are the ones the word actually has;
* the data branch at round zero is the LCU-compressed vector of the loaded
  family;
* the numerical access counts, the label count, the window ledger, the
  classical bit counts and the quantum space are computed, not asserted;
* the degenerate branches are exercised: the smallest legal insertion-time grid
  (`Mt = 0`, a single source node) and the zero source node, whose coefficient
  vanishes so that no preparation premise is needed there.
-/

set_option autoImplicit false

namespace Tests.LchsCompletionRegression

open scoped BigOperators ComplexOrder
open Matrix

/-! ## The concrete instance -/

/-- The data register of the anchor: two basis states. -/
abbrev DemoI : Type := Fin 2

/-- The absorbing potential of the anchor: the zero (positive semi-definite)
matrix field. -/
def demoL : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 0

/-- The Hamiltonian field of the anchor: the zero (Hermitian) matrix field. -/
def demoH : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 0

/-- The source field of the anchor: the constant first basis state. -/
def demoSource : ℝ → QState (Fin 2) := fun _ => Ket 0

/-- The input unitary of the anchor: the identity. -/
def demoInput : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- The source preparation unitaries of the anchor: the identity at every
insertion-time node. -/
def demoPrep : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 1

/-- The identity matrix is a unitary. -/
theorem demoInput_unitary : demoInput ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp [demoInput, Matrix.conjTranspose_one]

/-- The identity source preparation is a unitary. -/
theorem demoPrep_unitary (l : Fin 3) : demoPrep l ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp [demoPrep, Matrix.conjTranspose_one]

/-- The concrete source field is nonzero at every node, and its preparation
premise of the paper holds: the prepared state is the normalized source. -/
theorem demoSource_prep (l : Fin 3) :
    demoPrep l *ᵥ Ket (0 : Fin 2) =
      ((‖toEuclidean_fromVec (demoSource (inhTrapNode 2 0 1 l))‖⁻¹ : ℝ) : ℂ) •
        demoSource (inhTrapNode 2 0 1 l) := by
  have hn : ‖toEuclidean_fromVec (Ket (0 : Fin 2))‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket _)
  have hs : demoSource (inhTrapNode 2 0 1 l) = Ket (0 : Fin 2) := rfl
  simp [demoPrep, hs, hn, Matrix.one_mulVec, inv_one]

/-! ## The loaded program realises the analytic discrete sum -/

/-- **The strict consumer of the analytic discrete sum.**

On the concrete instance, the loaded two-direction trapezoidal family realises
the analytic Eq. (S19) `k`-sum plus the Eq. (S25) source sum as one vector on
the prepared input. -/
example :
    (∑ x, lchs2dCoeff demoSource 0 1 2 2 2 x •
        lchs2dUnitary demoL demoH 0 1 2 2 2 demoInput demoPrep x) *ᵥ
          (demoInput *ᵥ Ket (0 : Fin 2)) =
      (kTrapSum demoL demoH 0 1 2 2) *ᵥ (demoInput *ᵥ Ket (0 : Fin 2)) +
        inh2dTrapSourceSum demoL demoH demoSource 0 1 2 2 2 := by
  exact lchs2d_raw_vector_kTrapSum demoL demoH demoSource 0 1 2 2 2 demoInput demoPrep
    (0 : Fin 2) (demoInput_unitary) (fun l _ => demoSource_prep l)

/-- **The strict consumer of the actual compiled program.**

On the concrete instance and at three amplification rounds, the compiled word
on the loaded family is a unitary circuit and pays the derived slot counts. -/
example :
    IsUnitaryCircuit (staticLchsCompile (lchs2dCoeff demoSource 0 1 2 2 2)
        (lchs2dUnitary demoL demoH 0 1 2 2 2 demoInput demoPrep) demoInput
        ⟨0, by decide⟩ (0 : Fin 2) 3) ∧
      (staticLchsWord 3).count .selectF = 4 ∧
      (staticLchsWord 3).count .selectB = 3 ∧
      (staticLchsWord 3).count .inputF = 4 ∧
      (staticLchsWord 3).count .inputB = 3 ∧
      (staticLchsWord 3).count .coefF = 7 ∧
      (staticLchsWord 3).count .coefB = 7 ∧
      QueryCount (staticLchsCompile (lchs2dCoeff demoSource 0 1 2 2 2)
        (lchs2dUnitary demoL demoH 0 1 2 2 2 demoInput demoPrep) demoInput
        ⟨0, by decide⟩ (0 : Fin 2) 3) = 3 ∧
      (staticLchsWord 3).length = 34 := by
  obtain ⟨hcirc, _, hsf, hsb, hif, hib, hcf, hcb, hq, hlen⟩ :=
    lchs2d_program_expanded demoL demoH demoSource 0 1 2 2 2 demoInput demoPrep
      ⟨0, by decide⟩ (0 : Fin 2) 3 (by norm_num) (by norm_num) (by norm_num)
      continuous_const continuous_const (fun _ => Matrix.PosSemidef.zero)
      (fun _ => Matrix.isHermitian_zero) (demoInput_unitary) (fun l => demoPrep_unitary l)
  exact ⟨hcirc, hsf, hsb, hif, hib, hcf, hcb, hq, hlen⟩

/-- **The data branch really starts from the
loaded schedule.** -/
example :
    staticLchsDataBranch ⟨0, by decide⟩
        (Run (preparedMark (Finset.univ.filter
            (fun x : Fin (lchs2dLabelCount 2 2) × Fin 2 => x.1 = ⟨0, by decide⟩)))
          (staticLchsCompile (lchs2dCoeff demoSource 0 1 2 2 2)
            (lchs2dUnitary demoL demoH 0 1 2 2 2 demoInput demoPrep) demoInput
            ⟨0, by decide⟩ (0 : Fin 2) 0) (Ket (⟨0, by decide⟩, 0))) =
      (∑ j, (lchs2dCoeff demoSource 0 1 2 2 2 j /
        (coefficientMass (lchs2dCoeff demoSource 0 1 2 2 2) : ℂ)) •
          lchs2dUnitary demoL demoH 0 1 2 2 2 demoInput demoPrep j) *ᵥ
            (demoInput *ᵥ Ket (0 : Fin 2)) := by
  exact lchs2d_initial_data_branch demoL demoH demoSource 0 1 2 2 2 demoInput demoPrep
    ⟨0, by decide⟩ (0 : Fin 2) (by norm_num) (by norm_num) (by norm_num)
    continuous_const continuous_const (fun _ => Matrix.PosSemidef.zero)
    (fun _ => Matrix.isHermitian_zero) (demoInput_unitary) (fun l => demoPrep_unitary l)

/-! ## The numerical costs -/

/-- **The actual access counts of the compiled word.**

These are computed from the word itself, at a concrete number of rounds. -/
example :
    (staticLchsWord 0).count .selectF = 1 ∧
      (staticLchsWord 0).count .selectB = 0 ∧
      (staticLchsWord 0).count .coefF = 1 ∧
      (staticLchsWord 0).count .coefB = 1 ∧
      (staticLchsWord 0).length = 4 ∧
      (staticLchsWord 5).count .selectF = 6 ∧
      (staticLchsWord 5).count .inputB = 5 ∧
      (staticLchsWord 5).length = 54 := by
  simp [staticLchsWord]

/-- **The label count of the loaded family.**

The loaded family has the homogeneous `k`-trapezoid labels followed by the
source labels; the count is computed. -/
example : lchs2dLabelCount 2 2 = 3 + 3 * 3 ∧ lchs2dLabelCount 2 0 = 3 + 3 * 1 := by
  decide

/-- **The source-branch accesses are the actual label counts.** -/
example :
    lchs2dSelectPrepareCount 2 2 = 9 ∧
      lchs2dSelectInputAdjointCount 2 2 = 9 ∧
      lchs2dSourceStateCount 2 = 3 := by
  decide

/-- **The window ledger of a three-round window.** -/
example :
    (lchs2dWindowLedger 2 2 3).sourcePrepare = 4 * 9 ∧
      (lchs2dWindowLedger 2 2 3).sourceInputAdjoint = 4 * 9 ∧
      (lchs2dWindowLedger 2 2 3).sourceStates = 3 ∧
      (lchs2dWindowLedger 2 2 3).markQueries = 3 ∧
      (lchs2dWindowLedger 2 2 3).wordLength = 34 ∧
      (lchs2dWindowLedger 2 2 3).inputForward = 4 ∧
      (lchs2dWindowLedger 2 2 3).selectForward = 4 := by
  decide

/-- **The classical bit counts and the quantum space.** -/
example :
    lchsRegisterBits 9 = 4 ∧ lchsRegisterBits 3 = 2 ∧
      lchsClassicalBits 9 3 2 = 4 + 2 + 2 ∧
      lchsQuantumSpace 9 2 = 18 ∧
      lchsFixedGateCount 3 = 31 := by
  decide

/-- **The addressing capacity of the classical registers.** -/
example : 9 < 2 ^ (lchsRegisterBits 9) ∧ 3 < 2 ^ (lchsRegisterBits 3) ∧
    3 < 2 ^ (lchsRegisterBits 3) := by
  exact ⟨lchsRegisterBits_spec 9, lchsRegisterBits_spec 3, lchsRegisterBits_spec 3⟩

/-- **The resource account of the loaded setting.** -/
example :
    (lchsTheoremResources 9 3 2 2).labels = 9 ∧
      (lchsTheoremResources 9 3 2 2).window = 3 ∧
      (lchsTheoremResources 9 3 2 2).fixedGates = 31 ∧
      (lchsTheoremResources 9 3 2 2).oracleQueries = 3 ∧
      (lchsTheoremResources 9 3 2 2).classicalBits = 8 ∧
      (lchsTheoremResources 9 3 2 2).quantumSpace = 18 := by
  decide

/-! ## The degenerate branches -/

/-- **The smallest legal insertion-time grid.**

With `Mt = 0` the insertion-time grid has a single node, the source label
count collapses accordingly, and the family still runs on the program. -/
example :
    lchs2dLabelCount 2 0 = 6 ∧
      lchs2dSourceStateCount 0 = 1 ∧
      (lchs2dWindowLedger 2 0 1).sourcePrepare = 2 * 3 ∧
      (lchs2dWindowLedger 2 0 1).sourceStates = 1 := by
  decide

/-- **A zero source node contributes nothing.**

The loaded coefficient of a source node whose source vanishes is zero, so the
node needs no preparation premise: the program simply skips it. -/
example (p : Fin 3 × Fin 3) :
    lchs2dSourceCoeff (fun _ : ℝ => (0 : QState (Fin 2))) 0 1 2 2 2 p = 0 := by
  simp [lchs2dSourceCoeff, toEuclidean_fromVec]

/-- **The window of the loaded family is the analytic window.** -/
example :
    0 < staticLchsWindow (coefficientMass (lchs2dCoeff demoSource 0 1 2 2 2)) 1 := by
  exact (lchs2d_window_bound demoSource 0 1 2 2 2 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1

/-! ## The CAP scenario, the printed three-factor form and the sampling cost -/

/-- The constant absorbing potential of the CAP instance of the anchor: the
zero (Hermitian) matrix. -/
def demoCapL : Matrix (Fin 2) (Fin 2) ℂ := 0

/-- **The CAP scenario reaches the original
discretization.**

On the concrete CAP instance, the loaded Eq. (S19)/Eq. (S25) schedule with the
CAP branch realises the CAP-branch `k`-sum plus the unchanged source sum as one
vector. -/
example :
    (∑ x, lchs2dCoeff demoSource 0 1 2 2 2 x •
        capLoadedUnitary demoCapL demoH 0 1 2 2 2 demoInput demoPrep x) *ᵥ
          (demoInput *ᵥ Ket (0 : Fin 2)) =
      (∑ j : Fin 3, kTrapCoeff 2 2 j • capBranchUnitary demoCapL demoH (kTrapNode 2 2 j) 1) *ᵥ
          (demoInput *ᵥ Ket (0 : Fin 2)) +
        inh2dTrapSourceSum (fun _ => demoCapL) demoH demoSource 0 1 2 2 2 := by
  exact capLoaded_raw_vector demoCapL demoH demoSource 0 1 2 2 2 demoInput demoPrep
    (0 : Fin 2) (demoInput_unitary) (fun l _ => demoSource_prep l)

/-- **The printed three-factor form is the
standard propagator times the extra right-end factor.**

This is the source difference of Eq. (11) / Supplement Eq. (S87), recorded as a
difference and not resolved. -/
example :
    capPrintedThreeFactor demoCapL demoH 1 1 =
      orderedEvolution (fun u => Complex.I • (demoH u + (1 : ℝ) • demoCapL)) 0 1 *
        HamiltonianEvolution ((1 : ℝ) • demoCapL) (-1) := by
  exact capPrinted_threeFactor_extra demoCapL demoH 1 1
    (Matrix.isHermitian_zero) continuous_const (fun _ => Matrix.isHermitian_zero)

/-- **The degenerate branch: at the zero Cauchy label the extra
factor is the identity and the printed form coincides with the standard
propagator.** -/
example :
    capPrintedThreeFactor demoCapL demoH 0 1 =
      orderedEvolution (fun u => Complex.I • (demoH u + (0 : ℝ) • demoCapL)) 0 1 := by
  rw [capPrinted_threeFactor_extra demoCapL demoH 0 1
      (Matrix.isHermitian_zero) continuous_const (fun _ => Matrix.isHermitian_zero)]
  simp [hamiltonianEvolution_of_zero]

/-- **The CAP branch is a unitary.** -/
example : capBranchUnitary demoCapL demoH 1 1 ∈ unitaryGroup (Fin 2) ℂ := by
  exact capBranch_unitary demoCapL demoH 1 1
    (Matrix.isHermitian_zero) continuous_const (fun _ => Matrix.isHermitian_zero)

/-- **The hybrid-observable sampling cost is
derived from the actual program.** -/
example :
    lchsHybridSampleMaxQueries 4 = 2 * 3 ∧
      lchsHybridTotalQueries 4 10 = 60 ∧
      capFastForwardApplications = 1 := by
  decide

/-! ## The HAM-T query model, the ancilla and the fair-bit certification -/

/-- The Hamiltonian alphabet of the anchor: two letters. -/
abbrev DemoJ : Type := Fin 2

/-- The concrete Hamiltonian coefficients of the anchor. -/
def demoTaylorH : DemoJ → ℝ := fun j => (j.val : ℝ)

/-- **The HAM-T query and gate
counts of the actual Taylor word.** -/
example :
    lchsHamTQueryCount (I := Fin 1) demoTaylorH 0 1 3 = 3 ∧
      lchsHamTGateCount (I := Fin 1) demoTaylorH 0 1 3 = 9 := by
  exact ⟨lchsHamTQueryCount_eq (I := Fin 1) demoTaylorH 0 1 3,
    lchsHamTGateCount_eq (I := Fin 1) demoTaylorH 0 1 3⟩

/-- **The native order achieves the dyadic
precision.** -/
example :
    2 ^ 4 ≤ (lchsHamTNativeOrder 4 + 1).factorial ∧
      (∀ j < lchsHamTNativeOrder 4, (j + 1).factorial < 2 ^ 4) ∧
      lchsHamTNativeOrder 4 ≤ 2 * 4 + 1 := by
  exact lchsHamTNativeOrder_spec 4

/-- **The Taylor word register and
its ancilla bits.**

On a two-letter alphabet the word register of order `K` has `2^(K+1)+1`
labels, and the ancilla bits address all of them. -/
example :
    taylorWordLabelCount (Fin 2) 2 = 9 ∧
      taylorAncillaBits (Fin 2) 2 = 4 ∧
      (Finset.univ : Finset (TaylorWordLabel (Fin 2) 2)).card = 9 ∧
      (Finset.univ : Finset (TaylorWordLabel (Fin 2) 2)).card ≤
        2 ^ (taylorAncillaBits (Fin 2) 2) := by
  refine ⟨by decide, by decide, by decide, taylorAncillaBits_spec 2⟩

/-- **The fair-bit certification accepts with
probability at least one half.**

The fair-bit source of three bits has eight equiprobable outcomes; the
certification accepts the four largest orders. -/
example : 1 / 2 ≤ hamTAcceptProb 3 (fun x => x.val ≥ 4) := by
  refine hamTAcceptProb_ge_half 3 (fun x => x.val ≥ 4) ?_
  have hc : ((Finset.univ : Finset (Fin (2 ^ 3))).filter
      (fun x => 4 ≤ x.val)).card = 4 := by decide
  norm_num [hc]

/-- **The fair-bit tail bound and
the expected number of repetitions.** -/
example :
    (hamTFailSeqCount 3 2 4 : ℝ) / (2 ^ 3 : ℝ) ^ 2 ≤ 1 / 2 ^ 2 ∧
      tsum (fun r : ℕ => (1 / 2 : ℝ) ^ r) ≤ 2 := by
  refine ⟨hamTFailFraction_le 3 2 4 (by norm_num) (by omega), hamTExpectedRepetitions_le_two⟩

/-- **The Ω(q) label accesses of the loaded
family.** -/
example :
    lchsWindowLabelAccesses 9 3 = 63 ∧
      9 ≤ lchsWindowLabelAccesses 9 3 := by
  exact lchsWindowLabelAccesses_spec 9 3

/-! ## The final residuals: the loaded node, the item-4 single-qubit gates and
the three theorem settings -/

/-- **The loaded insertion-time node.** -/
example :
    (lchsLoadedNode demoSource 0 1 2 ⟨1, by decide⟩).index = 1 ∧
      (lchsLoadedNode demoSource 0 1 2 ⟨1, by decide⟩).position =
        inhTrapNode 2 0 1 ⟨1, by decide⟩ ∧
      (lchsLoadedNode demoSource 0 1 2 ⟨1, by decide⟩).source =
        demoSource (inhTrapNode 2 0 1 ⟨1, by decide⟩) ∧
      (Finset.univ : Finset (Fin 3)).card = lchs2dSourceStateCount 2 := by
  refine ⟨lchsLoadedNode_index demoSource 0 1 2 ⟨1, by decide⟩,
    lchsLoadedNode_position demoSource 0 1 2 ⟨1, by decide⟩,
    lchsLoadedNode_source demoSource 0 1 2 ⟨1, by decide⟩,
    lchsLoadedNode_count 2⟩

/-- **The item-4 single-qubit gate
count of the Taylor phase operator.** -/
example :
    taylorPhaseGateCount (Fin 2) 2 = 9 ∧
      taylorPhaseGateCount (Fin 2) 2 = (Finset.univ : Finset (TaylorWordLabel (Fin 2) 2)).card ∧
      taylorPhaseGate demoTaylorH 1 2 =
        Matrix.diagonal (fun x => coefficientPhase (taylorCoeff demoTaylorH 1 2 x)) := by
  refine ⟨by decide, taylorPhaseGateCount_eq 2, taylorPhaseGate_diagonal demoTaylorH 1 2⟩

/-- **The three theorem settings.** -/
example :
    (lchsTh1Resources 9 3 2).labels = 9 ∧
      (lchsTh1Resources 9 3 2).fixedGates = 31 ∧
      (lchsTh1Resources 9 3 2).oracleQueries = 3 ∧
      (lchsTh2Resources 2 2 3 2).labels = 12 ∧
      (lchsTh2Resources 2 2 3 2).fixedGates = 31 ∧
      (lchsTh2Resources 2 2 3 2).oracleQueries = 3 ∧
      (lchsTh3Resources 2 2 3 2).fixedGates = 32 ∧
      (lchsTh3Resources 2 2 3 2).oracleQueries = 3 := by
  obtain ⟨h1, _, h3, h4, _, _⟩ := lchsTh1Resources_spec 9 3 2
  obtain ⟨k1, _, k3, k4, _, _⟩ := lchsTh2Resources_spec 2 2 3 2
  obtain ⟨_, _, j3, j4, _⟩ := lchsTh3Resources_spec 2 2 3 2
  exact ⟨h1, h3, h4, k1, k3, k4, j3, j4⟩

end Tests.LchsCompletionRegression

/-! ## The refined layer of the LCHS construction -/

namespace QatlibTests.LchsCompletionRegression.Refined
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder

/-- The joint `k`/time schedule is the cross product of the two grids. -/
example (M Mt : ℕ) : lchs2dLabelCount M Mt = (M + 1) + (M + 1) * (Mt + 1) ∧
    lchs32JointScheduleSize M Mt = (M + 1) * (Mt + 1) :=
  lchs32_joint_schedule_size M Mt

/-- The loaded source nodes are exactly the inserted-time grid. -/
example (Mt : ℕ) : (Finset.univ : Finset (Fin (Mt + 1))).card = lchs2dSourceStateCount Mt :=
  lchs32_source_node_count Mt

/-- The window ledger charges one preparation and one input adjoint per joint
schedule label. -/
example (M Mt m : ℕ) :
    (lchs2dWindowLedger M Mt m).sourcePrepare =
        (m + 1) * (Finset.univ : Finset (Fin (M + 1) × Fin (Mt + 1))).card ∧
      (lchs2dWindowLedger M Mt m).sourceInputAdjoint =
        (m + 1) * (Finset.univ : Finset (Fin (M + 1) × Fin (Mt + 1))).card :=
  lchs32_window_ledger_counts M Mt m

/-- The joint schedule's coefficient mass is the source's Lemma 5 budget. -/
example (b : ℝ → QState (Fin 1)) (s t : ℝ) (K M Mt : ℕ) (hst : s ≤ t) :
    coefficientMass (lchs2dCoeff b s t K M Mt) =
      lchs2dKMass K M * (1 + lchs2dSourceMass b s t Mt) :=
  lchs32_coefficient_mass b s t K M Mt hst

/-- The HAM-T access spends exactly `K` oracle queries and `2K + 3` fixed
gates. -/
example (h : Fin 1 → ℝ) (j₀ : Fin 1) (τ : ℝ) (K : ℕ) :
    lchsHamTQueryCount (I := Fin 1) h j₀ τ K = K ∧
      lchsHamTGateCount (I := Fin 1) h j₀ τ K = 2 * K + 3 :=
  ⟨lchs33_query_count h j₀ τ K, lchs33_gate_count h j₀ τ K⟩

/-- The native HAM-T order is at most `2m + 1` and its tight rate is the
source's log/loglog rate. -/
example (m : ℕ) : lchs33HamTOrder m ≤ 2 * m + 1 :=
  (lchs33_native_order_spec m).2.2

example : ∃ C m₀ : ℕ, 0 < C ∧ 2 ≤ m₀ ∧ ∀ m ≥ m₀,
    lchs33HamTOrder m * Nat.log 2 m ≤ C * m :=
  lchs33_tight_rate

/-- The expected number of fair-bit repetitions is at most two. -/
example : tsum (fun r : ℕ => (1 / 2 : ℝ) ^ r) ≤ 2 :=
  lchs33_expected_repetitions_le_two

/-- The CAP branch is the fast-forward factor followed by the interaction
factor, and the fast-forward is applied exactly once. -/
example (L : Matrix (Fin 1) (Fin 1) ℂ) (H : ℝ → Matrix (Fin 1) (Fin 1) ℂ) (k t : ℝ) :
    capBranchUnitary L H k t =
      HamiltonianEvolution (k • L) t *
        orderedEvolution (fun u => Complex.I • interactionGenerator (k • L) H u) 0 t ∧
      lchs34FastForwardApplications = 1 :=
  ⟨lchs34_branch_is_fastforward_then_interaction L H k t,
    lchs34_fast_forward_applications⟩

/-- One hybrid-observable sample costs exactly the source's query count. -/
example (m n : ℕ) : lchsHybridSampleMaxQueries m = 2 * (m - 1) ∧
    lchs34HybridSampleQueries m n = 2 * (m - 1) * n :=
  lchs34_hybrid_sample_queries m n

/-- The fixed-gate, register-bit and quantum-space budgets of the loaded
family. -/
example (k : ℕ) : lchs35FixedGateCount k = 9 * k + 4 :=
  lchs35_fixed_gate_count k

example (n : ℕ) : n < 2 ^ (lchs35RegisterBits n) :=
  lchs35_register_bits_spec n

example (N dataStates : ℕ) : lchs35QuantumSpace N dataStates =
    (Finset.univ : Finset (Fin N × Fin dataStates)).card :=
  lchs35_quantum_space_spec N dataStates

/-- The theorem-level resource ledgers of the source's Theorem 1. -/
example (N m dataStates : ℕ) :
    (lchsTh1Resources N m dataStates).labels = N ∧
      (lchsTh1Resources N m dataStates).window = m ∧
      (lchsTh1Resources N m dataStates).fixedGates = 9 * m + 4 ∧
      (lchsTh1Resources N m dataStates).oracleQueries = m :=
  lchs35_th1_resources N m dataStates

/-- The item-by-item wiring of the joint schedule: every joint label is
charged one source preparation and one source input adjoint, the window
charges that per-label count once per amplification round, and the
circuit-level effective loading of the source nodes is the reuse factor
`M + 1` per distinct node. -/
example (M Mt m : ℕ) :
    lchs32LabelSourcePrepare = 1 ∧ lchs32LabelSourceAdjoint = 1 ∧
      (lchs2dWindowLedger M Mt m).sourcePrepare =
        (m + 1) * (Finset.univ : Finset (Fin (M + 1) × Fin (Mt + 1))).card *
          lchs32LabelSourcePrepare ∧
      (lchs2dWindowLedger M Mt m).sourceInputAdjoint =
        (m + 1) * (Finset.univ : Finset (Fin (M + 1) × Fin (Mt + 1))).card *
          lchs32LabelSourceAdjoint ∧
      lchs32LabelSuccessRounds m = m ∧
      lchs2dSelectPrepareCount M Mt = lchs32SourceNodeReuse M * lchs2dSourceStateCount Mt ∧
      lchs2dSourceStateCount Mt = Mt + 1 :=
  ⟨(lchs32_label_wiring M Mt m).1, (lchs32_label_wiring M Mt m).2.1,
    (lchs32_label_wiring M Mt m).2.2.1, (lchs32_label_wiring M Mt m).2.2.2,
    lchs32_label_success_rounds m, (lchs32_source_node_loading M Mt).1,
    (lchs32_source_node_loading M Mt).2⟩

/-- **The joint schedule and loading endpoint.** -/
example : (∀ M Mt : ℕ, lchs2dLabelCount M Mt = (M + 1) + (M + 1) * (Mt + 1) ∧
      lchs32JointScheduleSize M Mt = (M + 1) * (Mt + 1)) ∧
    (∀ M Mt : ℕ, lchs32SourcePreparationCount M Mt = lchs2dSelectPrepareCount M Mt) ∧
    (∀ Mt : ℕ, (Finset.univ : Finset (Fin (Mt + 1))).card = lchs2dSourceStateCount Mt) ∧
    (∀ M Mt : ℕ, lchs2dSelectPrepareCount M Mt =
      (Finset.univ : Finset (Fin (M + 1) × Fin (Mt + 1))).card) ∧
    (∀ M Mt m : ℕ, lchs32LabelSourcePrepare = 1 ∧ lchs32LabelSourceAdjoint = 1 ∧
      (lchs2dWindowLedger M Mt m).sourcePrepare =
        (m + 1) * (Finset.univ : Finset (Fin (M + 1) × Fin (Mt + 1))).card *
          lchs32LabelSourcePrepare ∧
      (lchs2dWindowLedger M Mt m).sourceInputAdjoint =
        (m + 1) * (Finset.univ : Finset (Fin (M + 1) × Fin (Mt + 1))).card *
          lchs32LabelSourceAdjoint) ∧
    (∀ m : ℕ, lchs32LabelSuccessRounds m = m) ∧
    (∀ M Mt : ℕ, lchs2dSelectPrepareCount M Mt =
        lchs32SourceNodeReuse M * lchs2dSourceStateCount Mt ∧
      lchs2dSourceStateCount Mt = Mt + 1) :=
  clause32_endpoint

/-- **The HAM-T access and order endpoint.** -/
example : (∀ (h : Fin 1 → ℝ) (j₀ : Fin 1) (τ : ℝ) (K : ℕ),
      lchsHamTQueryCount (I := Fin 1) h j₀ τ K = K) ∧
    (∀ (h : Fin 1 → ℝ) (j₀ : Fin 1) (τ : ℝ) (K : ℕ),
      lchsHamTGateCount (I := Fin 1) h j₀ τ K = 2 * K + 3) ∧
    (∀ m : ℕ, lchs33HamTOrder m ≤ 2 * m + 1) ∧
    (∃ C m₀ : ℕ, 0 < C ∧ 2 ≤ m₀ ∧ ∀ m ≥ m₀,
      lchs33HamTOrder m * Nat.log 2 m ≤ C * m) ∧
    (∀ K : ℕ, (Finset.univ : Finset (TaylorWordLabel (Fin 1) K)).card
      ≤ 2 ^ (lchs33AncillaBits (Fin 1) K)) ∧
    (tsum (fun r : ℕ => (1 / 2 : ℝ) ^ r) ≤ 2) :=
  clause33_endpoint

/-- The sampling ledger of the hybrid observable: one sample prepares the
loaded source states, applies the fast-forward once and is measured once; `n`
samples reuse the loaded source states, apply the fast-forward `n` times, pay
the source's total query count and take `n` measurement shots. -/
example (m Mt n : ℕ) :
    (lchs34HybridSampleLedger m Mt).sourcePreparations = lchs2dSourceStateCount Mt ∧
      (lchs34HybridSampleLedger m Mt).fastForward = capFastForwardApplications ∧
      (lchs34HybridSampleLedger m Mt).queries = lchsHybridSampleMaxQueries m ∧
      (lchs34HybridSampleLedger m Mt).shots = 1 ∧
      (lchs34HybridTotalLedger m Mt n).sourcePreparations = lchs2dSourceStateCount Mt ∧
      (lchs34HybridTotalLedger m Mt n).fastForward = n * capFastForwardApplications ∧
      (lchs34HybridTotalLedger m Mt n).queries = lchsHybridTotalQueries m n ∧
      (lchs34HybridTotalLedger m Mt n).shots = n ∧
      lchsHybridTotalQueries m n = n * lchsHybridSampleMaxQueries m :=
  ⟨(lchs34_hybrid_sample_ledger m Mt).1, (lchs34_hybrid_sample_ledger m Mt).2.1,
    (lchs34_hybrid_sample_ledger m Mt).2.2.1, (lchs34_hybrid_sample_ledger m Mt).2.2.2,
    (lchs34_hybrid_total_ledger m Mt n).1, (lchs34_hybrid_total_ledger m Mt n).2.1,
    (lchs34_hybrid_total_ledger m Mt n).2.2.1, (lchs34_hybrid_total_ledger m Mt n).2.2.2,
    lchs34_total_sampling_queries m n⟩

/-- **The CAP branch and hybrid sampling endpoint.** -/
example : (∀ (L : Matrix (Fin 1) (Fin 1) ℂ) (H : ℝ → Matrix (Fin 1) (Fin 1) ℂ) (k t : ℝ),
      capBranchUnitary L H k t =
        HamiltonianEvolution (k • L) t *
          orderedEvolution (fun u => Complex.I • interactionGenerator (k • L) H u) 0 t) ∧
    (lchs34FastForwardApplications = 1) ∧
    (∀ m : ℕ, lchsHybridSampleMaxQueries m = 2 * (m - 1)) ∧
    (∀ m Mt : ℕ,
      (lchs34HybridSampleLedger m Mt).sourcePreparations = lchs2dSourceStateCount Mt ∧
        (lchs34HybridSampleLedger m Mt).fastForward = capFastForwardApplications ∧
        (lchs34HybridSampleLedger m Mt).queries = lchsHybridSampleMaxQueries m ∧
        (lchs34HybridSampleLedger m Mt).shots = 1) ∧
    (∀ m Mt n : ℕ,
      (lchs34HybridTotalLedger m Mt n).sourcePreparations = lchs2dSourceStateCount Mt ∧
        (lchs34HybridTotalLedger m Mt n).fastForward = n * capFastForwardApplications ∧
        (lchs34HybridTotalLedger m Mt n).queries = lchsHybridTotalQueries m n ∧
        (lchs34HybridTotalLedger m Mt n).shots = n) ∧
    (∀ m n : ℕ, lchsHybridTotalQueries m n = n * lchsHybridSampleMaxQueries m) :=
  tunableGoal_endpoint

/-- **The fixed-gate and space budget endpoint.** -/
example : (∀ k : ℕ, lchs35FixedGateCount k = 9 * k + 4) ∧
    (∀ n : ℕ, n < 2 ^ (lchs35RegisterBits n)) ∧
    (∀ (N : ℕ) (dataStates : ℕ), lchs35QuantumSpace N dataStates =
      (Finset.univ : Finset (Fin N × Fin dataStates)).card) ∧
    (∀ (N m Mt dataStates : ℕ),
      (lchs35ResourceLedger N m Mt dataStates).labels = N ∧
        (lchs35ResourceLedger N m Mt dataStates).window = m ∧
        (lchs35ResourceLedger N m Mt dataStates).fixedGates = 9 * m + 4 ∧
        (lchs35ResourceLedger N m Mt dataStates).oracleQueries = m) :=
  optGoal_endpoint

-- The `Next` layer statements are axiom-free.
#print axioms clause32_endpoint
#print axioms clause33_endpoint
#print axioms tunableGoal_endpoint
#print axioms optGoal_endpoint

end QatlibTests.LchsCompletionRegression.Refined
