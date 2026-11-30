/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeWalsh
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixedWord

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Qatlib.Foundations.PureStateMath Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.RiskEstimation.PolyRotation
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

namespace QatlibTests.OQNativeWordRegression

section
/-- Evaluation of the emitted native word equals the stated concrete matrix semantics. -/
theorem consume_NativeAndLadder_ccxTriplesCompile_reverse_matrix {N : ℕ} (ts : List (CcxTriple N))
    (h : ccxTriplesLegal ts) :
    reflectionProgramMatrix (ccxTriplesCompile ts.reverse) =
      (reflectionProgramMatrix (ccxTriplesCompile ts))ᴴ := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.ccxTriplesCompile_reverse_matrix ts h
end

section
/-- The actual reverse program restores the original register under its stated premises. -/
theorem consume_NativeMcxPositive_nativeAndLadder_uncompute {N : ℕ} (S ws : List (Fin N)) (t : Fin N)
    (h : subsetRotationFrameCorrected S t ws) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ)
      (reflectionCompile (ccxTriplesCompile (nativeAndLadder S ws).reverse))
      (Qatlib.Foundations.PureStateMath.Ket (subsetLadderBasisCorrected S ws x)) = Qatlib.Foundations.PureStateMath.Ket x := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeAndLadder_uncompute S ws t h x
end

section
/-- The emitted program has the displayed exact basis or coherent-fibre action. -/
theorem consume_NativeSignedMcx_nativeSignedMcx_basis {N : ℕ} (pattern : List (Fin N × Bool)) (t : Fin N)
    (ws : List (Fin N)) (hnd : (pattern.map Prod.fst++[t]++ws).Nodup)
    (hbudget : pattern.length-2 ≤ ws.length) (x : Reg N) (hclean : ∀ w∈ws,x w=false) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile (nativeSignedMcx pattern t ws))
      (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ pattern.all (fun p => x p.1 == p.2))) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeSignedMcx_basis pattern t ws hnd hbudget x hclean
end

section
/-- The emitted native program is legal under the displayed input and wire conditions. -/
theorem consume_NativeSignedMcx_nativeSignedMcx_legal {N : ℕ} (pattern : List (Fin N × Bool)) (t : Fin N)
    (ws : List (Fin N)) (hnd : (pattern.map Prod.fst++[t]++ws).Nodup)
    (hbudget : pattern.length-2 ≤ ws.length) : reflectionLegal (nativeSignedMcx pattern t ws) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeSignedMcx_legal pattern t ws hnd hbudget
end

section
/-- The compiled native word has exactly the stated elementary-instruction length. -/
theorem consume_NativeSignedMcx_nativeSignedMcx_length {N : ℕ} (pattern : List (Fin N × Bool)) (t : Fin N)
    (ws : List (Fin N)) (hbudget : pattern.length-2 ≤ ws.length) :
    (nativeSignedMcx pattern t ws).length = 2*(nativeNegativeWires pattern).length +
      (if pattern.length≤1 then 1 else 15*(2*pattern.length-3)) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeSignedMcx_length pattern t ws hbudget
end

section
/-- The same emitted program has the displayed exact query and elementary-gate counts. -/
theorem consume_NativeSignedMcx_nativeSignedMcx_counts {N : ℕ} (pattern : List (Fin N × Bool)) (t : Fin N)
    (ws : List (Fin N)) (hbudget : pattern.length-2 ≤ ws.length) :
    QueryCount (reflectionCompile (nativeSignedMcx pattern t ws)) = 0 ∧
    GateCount (reflectionCompile (nativeSignedMcx pattern t ws)) =
      2*(nativeNegativeWires pattern).length +
        (if pattern.length≤1 then 1 else 15*(2*pattern.length-3)) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeSignedMcx_counts pattern t ws hbudget
end

section
/-- The emitted program has the displayed exact basis or coherent-fibre action. -/
theorem consume_NativeSignedMcxFiber_nativeSignedMcx_fiber {N : ℕ} (pattern : List (Fin N × Bool))
    (work pivot : Fin N) (pool : List (Fin N))
    (hnd : (pattern.map Prod.fst++[work]++pool).Nodup)
    (hbudget : pattern.length-2 ≤ pool.length) (hpw : pivot≠work)
    (hcontrols : ∀ p∈pattern,p.1≠pivot) (hp : pivot∉pool)
    (x : Reg N) (hc : ∀ w∈pool,x w=false) (φ : QState Bool) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile (nativeSignedMcx pattern work pool))
      (multiWireState pivot x φ) =
      multiWireState pivot
        (Function.update x work (x work ^^ pattern.all (fun p => x p.1 == p.2))) φ := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeSignedMcx_fiber pattern work pivot pool hnd hbudget hpw hcontrols hp x hc φ
end

section
/-- The emitted program has the displayed exact basis or coherent-fibre action. -/
theorem consume_NativePredicateCircle_nativePredicateCircle_fiber {N : ℕ} (pattern : List (Fin N × Bool))
    (work pivot : Fin N) (pool : List (Fin N)) (r : Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)
    (hnd : (pattern.map Prod.fst++[work]++pool).Nodup)
    (hbudget : pattern.length-2 ≤ pool.length) (hpw : pivot≠work)
    (hpcontrols : ∀ p∈pattern,p.1≠pivot) (hp : pivot∉pool)
    (x : Reg N) (hc : ∀ w∈pool,x w=false) (hw : x work=false) (φ : QState Bool) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ)
      (reflectionCompile (nativePredicateCircleWord pattern work pivot pool r))
      (multiWireState pivot x φ) =
      multiWireState pivot x
        (ApplyGate (if pattern.all (fun p => x p.1 == p.2) then rotation r else 1) φ) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativePredicateCircle_fiber pattern work pivot pool r hnd hbudget hpw hpcontrols hp x hc hw φ
end

section
/-- The same emitted program has the displayed exact query and elementary-gate counts. -/
theorem consume_NativePredicateCircle_nativePredicateCircle_counts {N : ℕ} (pattern : List (Fin N × Bool))
    (work pivot : Fin N) (pool : List (Fin N)) (r : Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)
    (hbudget : pattern.length-2 ≤ pool.length) :
    QueryCount (reflectionCompile (nativePredicateCircleWord pattern work pivot pool r)) = 0 ∧
    GateCount (reflectionCompile (nativePredicateCircleWord pattern work pivot pool r)) =
      2*(2*(nativeNegativeWires pattern).length+
        (if pattern.length≤1 then 1 else 15*(2*pattern.length-3)))+6 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativePredicateCircle_counts pattern work pivot pool r hbudget
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown
/-- The finite native construction `consume_NativeKnownOpcode_legalCheck_iff` satisfies the displayed exact coordinate or algebraic relation. -/
theorem consume_NativeKnownOpcode_legalCheck_iff {N : ℕ} (g : Gate N) : legalCheck g=true ↔ Legal g := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown.legalCheck_iff g
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown
/-- Evaluation of the emitted native word equals the stated concrete matrix semantics. -/
theorem consume_NativeKnownOpcode_compile_matrix {N : ℕ} (g : Gate N) (hg : Legal g) :
    reflectionProgramMatrix (compile g)=matrix g := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown.compile_matrix g hg
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown
/-- Evaluation of the emitted native word equals the stated concrete matrix semantics. -/
theorem consume_NativeKnownWord_wordCompile_matrix {N : ℕ} (gs : List (Gate N)) (hg : wordLegal gs) :
    reflectionProgramMatrix (wordCompile gs)=wordMatrix gs := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown.wordCompile_matrix gs hg
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown
/-- The actual native inverse or adjoint satisfies the displayed operator identity. -/
theorem consume_NativeKnownWord_wordCompile_adjoint {N : ℕ} (gs : List (Gate N)) (hg : wordLegal gs) :
    reflectionProgramMatrix (wordCompile (adjointWord gs)) =
      (reflectionProgramMatrix (wordCompile gs))ᴴ := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown.wordCompile_adjoint gs hg
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown
/-- The actual native inverse or adjoint satisfies the displayed operator identity. -/
theorem consume_NativeKnownWord_wordCompile_adjoint_tensor {H : Type*} [DecidableEq H] {N : ℕ}
    (gs : List (Gate N)) (hg : wordLegal gs) :
    reflectionProgramMatrix (wordCompile (adjointWord gs)) ⊗ₖ (1 : Matrix H H ℂ) =
      (reflectionProgramMatrix (wordCompile gs) ⊗ₖ (1 : Matrix H H ℂ))ᴴ := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown.wordCompile_adjoint_tensor gs hg
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown
/-- The actual reverse program restores the original register under its stated premises. -/
theorem consume_NativeKnownWord_wordCompile_roundTrip {N : ℕ} (gs : List (Gate N)) (hg : wordLegal gs) (ψ : QState (Reg N)) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile (wordCompile (gs++adjointWord gs))) ψ=ψ := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown.wordCompile_roundTrip gs hg ψ
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown
/-- The same emitted program has the displayed exact query and elementary-gate counts. -/
theorem consume_NativeKnownWord_wordCompile_counts {N : ℕ} (gs : List (Gate N)) :
    QueryCount (reflectionCompile (wordCompile gs))=0 ∧
    GateCount (reflectionCompile (wordCompile gs))=(gs.map gateCost).sum := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeKnown.wordCompile_counts gs
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixed
/-- Evaluation of the emitted native word equals the stated concrete matrix semantics. -/
theorem consume_NativeMixedWord_wordCompile_evaluate {N : ℕ} (O : Matrix (Reg N) (Reg N) ℂ) (gs : List (Gate N)) (hg : wordLegal gs) :
    evaluate O (wordCompile gs)=wordMatrix O gs := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixed.wordCompile_evaluate O gs hg
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixed
/-- The actual native inverse or adjoint satisfies the displayed operator identity. -/
theorem consume_NativeMixedWord_wordCompile_adjoint {N : ℕ} (O : Matrix (Reg N) (Reg N) ℂ) (gs : List (Gate N)) (hg : wordLegal gs) :
    evaluate O (wordCompile (adjointWord gs))=(evaluate O (wordCompile gs))ᴴ := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixed.wordCompile_adjoint O gs hg
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixed
/-- The actual reverse program restores the original register under its stated premises. -/
theorem consume_NativeMixedWord_wordCompile_roundTrip {N : ℕ} (O : Matrix (Reg N) (Reg N) ℂ) (hO : O∈unitaryGroup (Reg N) ℂ)
    (gs : List (Gate N)) (hg : wordLegal gs) (ψ : QState (Reg N)) :
    ApplyGate (evaluate O (wordCompile (gs++adjointWord gs))) ψ=ψ := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixed.wordCompile_roundTrip O hO gs hg ψ
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixed
/-- The same emitted program has the displayed exact query and elementary-gate counts. -/
theorem consume_NativeMixedWord_wordCompile_counts {N : ℕ} (gs : List (Gate N)) :
    adjointQueryCount (wordCompile gs)=(gs.map queryCost).sum ∧
    adjointGateCount (wordCompile gs)=(gs.map gateCost).sum := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixed.wordCompile_counts gs
end

section
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixed
/-- The same emitted program has the displayed exact query and elementary-gate counts. -/
theorem consume_NativeMixedWord_wordCompile_adjoint_counts {N : ℕ} (gs : List (Gate N)) :
    adjointQueryCount (wordCompile (adjointWord gs))=adjointQueryCount (wordCompile gs) ∧
    adjointGateCount (wordCompile (adjointWord gs))=adjointGateCount (wordCompile gs) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeMixed.wordCompile_adjoint_counts gs
end

end QatlibTests.OQNativeWordRegression
