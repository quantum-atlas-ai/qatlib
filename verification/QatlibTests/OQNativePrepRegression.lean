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

namespace QatlibTests.OQNativePrepRegression

section
/-- The finite native construction `consume_NativeLittleEndian_sourceLEEquiv_val` satisfies the displayed exact coordinate or algebraic relation. -/
theorem consume_NativeLittleEndian_sourceLEEquiv_val {m : ℕ} (x : Reg m) :
    (sourceLEEquiv m x).val = ∑ j : Fin m, (if x j then 1 else 0)*2^j.val := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.sourceLEEquiv_val x
end

section
/-- The concrete rectangular frame has identity Gram matrix. -/
theorem consume_NativeLabelPadding_sourceLabelFrame_isometry (m n : ℕ) (h : n+1 ≤ 2^m) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (sourceLabelFrame m n h) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.sourceLabelFrame_isometry m n h
end

section
/-- The selected pivot or finite scan satisfies the displayed exact bit and minimality condition. -/
theorem consume_NativePivotSelection_firstSetBit_minimal {m : ℕ} (x : Reg m) (hx : x≠fun _ => false) (j : Fin m)
    (hj : j.val < (firstSetBit x hx).val) : x j=false := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.firstSetBit_minimal x hx j hj
end

section
/-- The finite native construction `consume_HouseholderRotationTable_tableHouseholder_conjugation` satisfies the displayed exact coordinate or algebraic relation. -/
theorem consume_HouseholderRotationTable_tableHouseholder_conjugation {n : ℕ} (rs : List (Fin n × Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)) :
    tableGivens rs * Qatlib.Foundations.PureStateMath.Reflection.ReflectionAbout (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.Ket (none : Option (Fin n)))) * (tableGivens rs)ᴴ =
      tableHouseholder rs := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.tableHouseholder_conjugation rs
end

section
/-- The actual native matrix satisfies the stated frame-transport identity. -/
theorem consume_NativeBinaryHouseholder_sourceBinaryHouseholder_frame (m n : ℕ) (h : n+1≤2^m) (pivots : Fin n → Fin m)
    (rs : List (Fin n × Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)) (hp : ∀ r∈rs,(r.1.val+1).testBit (pivots r.1).val=true) :
    sourceBinaryHouseholder m n h pivots rs * sourceLabelFrame m n h =
      sourceLabelFrame m n h * tableHouseholder rs := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.sourceBinaryHouseholder_frame m n h pivots rs hp
end

section
/-- The actual native program gives the displayed projected unitary encoding. -/
theorem consume_NativeAutoPrep_autoNativePrepOps_encoding (n : ℕ) (rs : List (Fin n × Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)) :
    Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding (tableHouseholder rs)
      (reflectionProgramMatrix (NativeKnown.wordCompile (autoNativePrepOps n rs)))
      (weightFrame (nativeLabelWidth n) (nativePoolWidth n) *
        sourceLabelFrame (nativeLabelWidth n) n (nativeLabelCapacity n))
      (weightFrame (nativeLabelWidth n) (nativePoolWidth n) *
        sourceLabelFrame (nativeLabelWidth n) n (nativeLabelCapacity n)) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.autoNativePrepOps_encoding n rs
end

section
/-- The actual native inverse or adjoint satisfies the displayed operator identity. -/
theorem consume_NativeAutoPrep_autoNativePrepOps_inverse (n : ℕ) (rs : List (Fin n × Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)) :
    reflectionProgramMatrix (NativeKnown.wordCompile (NativeKnown.adjointWord (autoNativePrepOps n rs))) =
      (reflectionProgramMatrix (NativeKnown.wordCompile (autoNativePrepOps n rs)))ᴴ := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.autoNativePrepOps_inverse n rs
end

section
/-- The compiled known preparation uses no unknown-oracle queries. -/
theorem consume_NativeAutoPrep_autoNativePrepOps_queries (n : ℕ) (rs : List (Fin n × Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)) :
    QueryCount (reflectionCompile (NativeKnown.wordCompile (autoNativePrepOps n rs)))=0 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.autoNativePrepOps_queries n rs
end

section
/-- The actual finite construction obeys the displayed quantitative bound with its parameter guards. -/
theorem consume_NativeAutoPrep_pivotTableTests_bound (m n : ℕ) (h : n+1≤2^m) (rs : List (Fin n × Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)) :
    pivotTableTests m n h rs ≤ rs.length*m := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.pivotTableTests_bound m n h rs
end

section
/-- The concrete matrix entries have the displayed exact coordinate formula. -/
theorem consume_NativeWalsh_nativeWalshOps_entry {N : ℕ} (ws : List (Fin N)) (hn : ws.Nodup) (y x : Reg N) :
    reflectionProgramMatrix (NativeKnown.wordCompile (nativeWalshOps ws)) y x=
      if ∀ k : Fin N,k∉ws → y k=x k then (ws.map (fun w => Hadamard (y w) (x w))).prod else 0 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeWalshOps_entry ws hn y x
end

section
/-- The actual matrix or program has the displayed value on its origin column. -/
theorem consume_NativeWalsh_nativeWalshOps_zero_column {N : ℕ} (ws : List (Fin N)) (hn : ws.Nodup)
    (x : Reg N) (hx : ∀ w∈ws,x w=false) (y : Reg N) :
    reflectionProgramMatrix (NativeKnown.wordCompile (nativeWalshOps ws)) y x=
      if ∀ k : Fin N,k∉ws → y k=x k then ((Real.sqrt 2 : ℂ)⁻¹)^ws.length else 0 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeWalshOps_zero_column ws hn x hx y
end

section
/-- The same emitted program has the displayed exact query and elementary-gate counts. -/
theorem consume_NativeWalsh_nativeWalshOps_counts {N : ℕ} (ws : List (Fin N)) :
    QueryCount (reflectionCompile (NativeKnown.wordCompile (nativeWalshOps ws)))=0 ∧
    GateCount (reflectionCompile (NativeKnown.wordCompile (nativeWalshOps ws)))=ws.length := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeWalshOps_counts ws
end

section
/-- The actual native inverse or adjoint satisfies the displayed operator identity. -/
theorem consume_NativeWalsh_nativeWalshOps_selfadjoint {N : ℕ} (ws : List (Fin N)) (hn : ws.Nodup) :
    (reflectionProgramMatrix (NativeKnown.wordCompile (nativeWalshOps ws)))ᴴ=
      reflectionProgramMatrix (NativeKnown.wordCompile (nativeWalshOps ws)) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeWalshOps_selfadjoint ws hn
end

section
/-- The concrete column has the displayed exact Born probability. -/
theorem consume_NativeWalsh_nativeWalshLabelMatrix_probability (m : ℕ) (i : Fin (2^m)) :
    Complex.normSq (nativeWalshLabelMatrix m i 0)=((2^m : ℕ) : ℝ)⁻¹ := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.nativeWalshLabelMatrix_probability m i
end

end QatlibTests.OQNativePrepRegression
