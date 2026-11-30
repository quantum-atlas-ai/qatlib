/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
public import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.WorkspaceCleanReleaseCoreRegression
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QspSimulation.Achievability.HasRealParity
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace WorkspaceCleanRelease
open Matrix
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
open scoped Classical ComplexOrder BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section

-- A legal empty program with no data bits requires no artificial nonemptiness premise and allocates no ancilla bits.
example (ρ : Qatlib.Foundations.PureStateMath.Operator 1) :
    workspaceTraces (1 : Qatlib.Foundations.PureStateMath.Operator (2^0)) (compileWord 0 []) ρ = [⟨1,ρ,true,0,[]⟩] := by
  simpa only [wordTrace,wordMatrix,Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_apply,Matrix.one_mul,Matrix.conjTranspose_one,
    Matrix.mul_one,wordQueries,wordReports] using compileWord_traces (1 : Qatlib.Foundations.PureStateMath.Operator (2^0)) [] ρ

example : (wordResources 0 []).peakSpace=0 := rfl

example : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal 4 (phaseCodes 3 2)=true := phaseCodes_legal 3 2
example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 4 (phaseCodes 3 2))=4 :=
  (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit_counts 4 (phaseCodes 3 2)).2
example : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal 4 (.cx 3 3)=false := rfl

-- The |1><1| component of a dirty ancilla bit cannot be released by keeping only the clean Kraus terms.
def dirty : Qatlib.Foundations.PureStateMath.Operator (1*2) := !![0,0;0,1]

/-- Verifies the `frame0` regression under its original hypotheses. -/
theorem frame0 : allocationFrame 1 0 = !![1;0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [allocationFrame,auxiliaryKet,Matrix.reindex_apply,Matrix.kroneckerMap_apply,
      Fin.modNat,Fin.divNat,Matrix.one_apply]

/-- Verifies the `frame1` regression under its original hypotheses. -/
theorem frame1 : allocationFrame 1 1 = !![0;1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [allocationFrame,auxiliaryKet,Matrix.reindex_apply,Matrix.kroneckerMap_apply,
      Fin.modNat,Fin.divNat,Matrix.one_apply]

example : (readRelease 1).branch 0 dirty=0 := by
  rw [readRelease_branch,frame0]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [dirty,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

example : (release 1).branch 0 dirty=1 := by
  rw [release_branch,Fin.sum_univ_two,frame0,frame1]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [dirty,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

-- An arbitrary original operator and an arbitrary entangled reference; the input is not assumed to be a product state or positive.
example (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^3)*1)) :
    (release (2^3)).branch 0 (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (nativePhase 3 2) ((allocate (2^3)).branch 0 ρ)) =
      Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (nativeDataPhase 3 2) ρ := nativePhase_release 3 2 ρ

example (R : ℕ) (X : Matrix (Fin ((2^2)*1) × Fin R) (Fin ((2^2)*1) × Fin R) ℂ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft ((release (2^2)).branch 0)
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (nativePhase 2 1)) (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft ((allocate (2^2)).branch 0) X)) =
      Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (nativeDataPhase 2 1)) X := cleanPhase_reference 2 1 R X

example (R : ℕ) (X : Matrix (Fin R × Fin 8) (Fin R × Fin 8) ℂ) (hX : X.IsHermitian) :
    (Qatlib.Concepts.AdaptiveCP.BranchTrace.ChannelAmplification ((release 4).branch 0) R X).traceNorm ≤ X.traceNorm :=
  release_reference_error 4 R X hX

def signalInput : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1) := Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.Ket (signalLayout false))
def signalOutput (x : ℝ) (k : ℕ) : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1) :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (wordMatrix (signalOracle x) (chebyshevOps k)) signalInput

-- The full output of the actual native circuit, not merely an invocation of the polynomial's name or a cost field.
example (x : ℝ) (k : ℕ) :
    workspaceTraces (signalOracle x) (compileWord 1 (chebyshevOps k)) signalInput =
      [⟨1,signalOutput x k,true,k,wordReports (chebyshevOps k)⟩] := by
  rw [compileWord_traces]
  simp only [wordTrace,chebyshevOps_counts,signalOutput]

/-- Verifies the `signalOutput_zero` regression under its original hypotheses. -/
theorem signalOutput_zero (x : ℝ) (hx : x∈Set.Icc (-1) 1) (k : ℕ) :
    signalOutput x k (signalLayout false) (signalLayout false) =
      (Complex.ofReal ((Polynomial.Chebyshev.T ℝ (k:ℤ)).eval x))^2 := by
  rw [signalOutput,signalInput,Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_outerProduct]
  change ((wordMatrix (signalOracle x) (chebyshevOps k) *ᵥ Qatlib.Foundations.PureStateMath.Ket (signalLayout false)) (signalLayout false))*
    star ((wordMatrix (signalOracle x) (chebyshevOps k) *ᵥ Qatlib.Foundations.PureStateMath.Ket (signalLayout false)) (signalLayout false)) = _
  have hv : (wordMatrix (signalOracle x) (chebyshevOps k) *ᵥ Qatlib.Foundations.PureStateMath.Ket (signalLayout false)) (signalLayout false) =
      wordMatrix (signalOracle x) (chebyshevOps k) (signalLayout false) (signalLayout false) := by
    simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  rw [hv,chebyshevOps_response x hx k]
  simp only [Complex.star_def,Complex.conj_ofReal,pow_two]

example : signalOutput 0 2 (signalLayout false) (signalLayout false)=1 := by
  rw [signalOutput_zero 0 (by constructor <;> norm_num) 2]
  norm_num [Polynomial.Chebyshev.T_two]

example : signalOutput (1/2) 2 (signalLayout false) (signalLayout false)=1/4 := by
  rw [signalOutput_zero (1/2) (by constructor <;> norm_num) 2]
  norm_num [Polynomial.Chebyshev.T_two]

example : (wordResources 1 (chebyshevOps 2)).queries=2 ∧
    (wordResources 1 (chebyshevOps 2)).basicGates=16 ∧
    (wordResources 1 (chebyshevOps 2)).depth=26 ∧
    (wordResources 1 (chebyshevOps 2)).peakSpace=2 := by
  decide

-- The width histories of both the inversion and the release are present; four consecutive phases do not accumulate an occupancy of four ancilla bits.
example (x : ℝ) :
    ((wordTrace (signalOracle x) (chebyshevOps 2) signalInput).widths).count 2=20 := by
  change (wordWidths (chebyshevOps 2)).count 2=20
  decide

example (U : Qatlib.Foundations.PureStateMath.Operator (2^1)) (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1)) :
    (measuredTraces U (stoppingProgram 1 0 3) ρ).map (fun t => t.native.queries)=[1,2,3,3] := by
  rw [stoppingProgram_measured]
  rfl

example (U : Qatlib.Foundations.PureStateMath.Operator (2^1)) (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1)) :
    (measuredTraces U (stoppingProgram 1 0 3) ρ).map (fun t => t.gates)=[4,8,12,12] := by
  rw [stoppingProgram_measured]
  rfl

example (U : Qatlib.Foundations.PureStateMath.Operator (2^1)) (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1)) :
    (measuredTraces U (stoppingProgram 1 0 3) ρ).map (fun t => t.instruments)=[3,6,9,9] := by
  rw [stoppingProgram_measured]
  rfl

example (U : Qatlib.Foundations.PureStateMath.Operator (2^1)) (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1)) :
    (measuredTraces U (stoppingProgram 1 0 3) ρ).map (fun t => t.native.accepted)=[true,true,true,false] := by
  rw [stoppingProgram_measured]
  rfl

example (U : Qatlib.Foundations.PureStateMath.Operator (2^1)) (hU : U∈Matrix.unitaryGroup (Fin (2^1)) ℂ)
    (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1)) (hρ : Matrix.trace ρ=1) :
    (((workspaceTraces U (stoppingProgram 1 0 3) ρ).filter (fun t => !t.accepted)).map workspaceMass).sum=1/8 := by
  rw [stoppingProgram_failed_mass U hU 0 3 ρ,hρ]
  norm_num

-- The truncation does not discard quantum data; the final failed branch still contains the complete conjugated output of the same three-round execution.
example (U : Qatlib.Foundations.PureStateMath.Operator (2^1)) (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1)) :
    (rejectedTrace U 0 3 ρ).native =
      ⟨1,(1/8 : ℂ) • Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (stopRound U 0 ^ 3) ρ,false,3,(rejectedTrace U 0 3 ρ).native.outcomes⟩ := by
  simpa only [show (1/2 : ℂ)^3=1/8 by norm_num] using rejectedTrace_native U 0 3 ρ

example (U : Qatlib.Foundations.PureStateMath.Operator (2^1)) (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1)) :
    measuredTraces U (stoppingProgram 1 0 0) ρ=[haltMeasured false ρ] := rfl

end
end WorkspaceCleanRelease

end QatlibTests.WorkspaceCleanReleaseCoreRegression
