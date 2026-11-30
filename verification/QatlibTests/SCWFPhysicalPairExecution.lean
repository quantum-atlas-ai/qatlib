/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.SpinorSampling.Retained.PhysicalCapture
public import Qatlib.Concepts.SpinorSampling.Retained.PhysicalBell
public import Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.PaidBell

@[expose] public section


/-! Strict physical consumers preserve the unknown retained spin and literal full-register Born semantics. -/

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SpinorSampling.FiniteExecution.MeasuredReset
open Qatlib.Concepts.SpinorSampling.Retained.NativeCapture
open Qatlib.Concepts.SpinorSampling.Retained.PhysicalCapture
open Qatlib.Concepts.SpinorSampling.Retained.PhysicalBell

namespace QatlibTests.SCWFPhysicalPairExecution

/-- Cleanup acts on the actual full-register coherent unknown spin, rather than a classical replacement. -/
theorem coherent_cleanup_retains_spin {n : ℕ} (ws : List (Fin n)) (k : Fin n) (hk : k∉ws)
    (x : Reg n) (u : Bool → ℂ) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (measuredClearProgram ws x)
      (∑ b : Bool, u b • Ket (Function.update x k b)) =
      ∑ b : Bool, u b • Ket (Function.update (measuredClearBits ws x) k b) :=
  measuredClearProgram_quantum_retained ws k hk x u

/-- First capture followed by measured cleanup leaves all other physical wires clean. -/
theorem first_capture_cleanup_complete {n : ℕ} (a b c : Fin n) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (z : Reg n) (u : Bool → ℂ) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ)
      (measuredClearProgram (retainedCleanupWires b)
        (tofEmb a b c (captureReg false false false) z))
      (Run (1 : Matrix (Reg n) (Reg n) ℂ) (captureSwapProgram n a b)
        (physicalTripleState a b c z (captureTriple u (Ket false) (Ket false)))) =
      ∑ s : Bool, u s • Ket (Function.update (fun _ : Fin n => false) b s) :=
  physical_first_capture_cleanup a b c hab hac hbc z u

/-- The second actual three-CX full-register capture preserves the retained first spin. -/
theorem second_capture_preserves_storage {n : ℕ} (a b c : Fin n) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (z : Reg n) (u v : Bool → ℂ) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (captureSwapProgram n a c)
      (physicalTripleState a b c z (captureTriple v u (Ket false))) =
      physicalTripleState a b c z (captureTriple (Ket false) u v) :=
  physical_second_capture a b c hab hac hbc z u v

/-- The actual full-register same-slot Bell circuit supplies precisely the local Born weight, with all spectators explicit. -/
theorem full_register_Born_complete {n : ℕ} (a b : Fin n) (hab : a≠b) (z : Reg n)
    (φ : QState (Reg 2)) (matched : Bool) (r : Reg 2) :
    BornProb (Run (1 : Matrix (Reg n) (Reg n) ℂ) (physicalBellProgram a b matched)
      (physicalPairState a b z φ)) (physicalPairRegister a b z r) =
      BornProb (Run (1 : Matrix (Reg 2) (Reg 2) ℂ) (postCaptureProgram matched) φ) r :=
  physicalBellProgram_Born a b hab z φ matched r

/-- The reset fee is derived from the actual conditional native word, with no target query. -/
theorem actual_cleanup_native_counts {n : ℕ} (ws : List (Fin n)) (x : Reg n) :
    GateCount (measuredClearProgram ws x) ≤ 6*ws.length ∧
      QueryCount (measuredClearProgram ws x)=0 := measuredClearProgram_counts ws x

/-- The full-register conditional word pays its actual native gate count on every branch. -/
theorem actual_Bell_native_counts {n : ℕ} (a b : Fin n) (matched : Bool) :
    GateCount (physicalBellProgram a b matched)=(if matched then 2 else 0) ∧
      QueryCount (physicalBellProgram a b matched)=0 := physicalBellProgram_counts a b matched

end QatlibTests.SCWFPhysicalPairExecution
