/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Budget
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Factor

@[expose] public section

/-!
# Compiling the entries of a known local unitary

The matrix entries are inputs. The algorithm computes every
data-dependent parameter of a list of single-qubit matrices and
CNOT gates. It uses unit-cost exact real arithmetic, nonnegative
square roots and real zero tests. Fixed gates and wire permutations
are supplied independently of the matrix. The numerical count
excludes index and list handling.

This addresses circuit decomposition in arXiv:1901.07653v3,
Eq. (36). It does not compute the input matrix exponential, approximate
gates over a finite alphabet or assert a bit complexity bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CircuitImpl.MultiControl

open Synthesis

variable {m q : ℕ}

/-- Run elimination, then compile the same two-level word. -/
def synthesize (hq : 0 < q) (U : Matrix (Reg q) (Reg q) ℂ) :
    DenseElimination.Run (List (ReflectionGate q)) :=
  (decompose U).bind (nativeWord hq)

/-- Exact execution on every input with simultaneous parameter,
gate and query counts for the returned list. -/
theorem synthesize_spec (hq : 0 < q) {U : Matrix (Reg q) (Reg q) ℂ}
    (hU : U ∈ unitaryGroup (Reg q) ℂ) :
    let r := synthesize hq U
    Implements U r.value ∧
      Implements (twoLevelProgram (decompose U).value) r.value ∧
      r.work ≤ workBound q ∧ r.value.length ≤ gateBound q ∧
      QueryCount (reflectionCompile r.value) = 0 ∧
      GateCount (reflectionCompile r.value) = r.value.length ∧
      cnots r.value ≤ gateBound q ∧
      ∀ ψ : QState (Reg q), Run 1 (reflectionCompile r.value) ψ = U *ᵥ ψ := by
  obtain ⟨hl,he,hn,hw⟩ := decompose_spec hU
  obtain ⟨hi,hg,hr⟩ := nativeWord_spec hq _ hl
  rw [hn] at hg hr
  intro r
  have h : Implements U r.value := ⟨hi.1, hi.2.trans he⟩
  refine ⟨h,hi,Nat.add_le_add hw hr,hg,queryCount_reflectionCompile _,
    gateCount_reflectionCompile _,?_,?_⟩
  · exact (cnots_le r.value).trans ((gateCount_reflectionCompile r.value).trans_le hg)
  · intro ψ
    rw [run_reflectionCompile, h.2]
    rfl

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
