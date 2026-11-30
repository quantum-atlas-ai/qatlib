/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.SpinorSampling.Retained.NativeCapture
public import Qatlib.Concepts.SpinorSampling.FiniteExecution.ElementaryReadout
public import Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.PaidCurrent

@[expose] public section


open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.SCWFNullComparatorComponents
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBridge
open Qatlib.Concepts.SpinorSampling.NativeRecords.RawCurrentRecords
open Qatlib.Concepts.SpinorSampling.Retained.NativeCapture
open Qatlib.Concepts.SpinorSampling.FiniteExecution.ElementaryReadout
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk

/-- The actual three native CX gates interchange the selected physical wires on the entire register, preserving every address and spectator amplitude. -/
theorem complete_register_capture (n : ℕ) (i j : Fin n) (hij : i≠j)
    (ψ : QState (Reg n)) (x : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (captureSwapProgram n i j) ψ x =
      ψ (fun k => if k=i then x j else if k=j then x i else x k) :=
  captureSwapProgram_amplitude n i j hij ψ x

/-- The second real capture consumes a fresh input while keeping exactly the previously stored first spin and clean live wire. -/
theorem actual_sequential_capture_state (u v : Bool → ℂ) :
    Run (1 : Matrix (Reg 3) (Reg 3) ℂ) (captureSwapProgram 3 0 2)
      (captureTriple v (firstStoredSpin u)
        (Qatlib.Foundations.PureStateMath.Ket false)) =
      captureTriple (Qatlib.Foundations.PureStateMath.Ket false) u v := by
  rw [firstStoredSpin_eq,second_capture_preserves_first]

/-- The elementary paid current word has exactly the original complete-register Run, including its phase and all work wires. -/
theorem native_current_elementary_run (d r : ℕ) (j : Fin d) (coin : Bool)
    (ψ : QState (Reg (registerWidth d r))) :
    Run (1 : Matrix (Reg (registerWidth d r)) (Reg (registerWidth d r)) ℂ)
      (paidNativeProgram (velocityWord d r j coin)) ψ =
      Run (1 : Matrix (Reg (registerWidth d r)) (Reg (registerWidth d r)) ℂ)
        (velocityProgram d r j coin) ψ :=
  paidNativeProgram_run (velocityWord d r j coin) ψ

/-- Actual current gate counts include two paid T-daggers for the S-dagger and no target query. -/
theorem native_current_elementary_counts (d r : ℕ) (j : Fin d) (coin : Bool) (hr : 2≤r) :
    GateCount (paidNativeProgram (velocityWord d r j coin))=15*(r-1)^2+5 ∧
      QueryCount (paidNativeProgram (velocityWord d r j coin))=0 :=
  paid_velocity_program_counts d r j coin hr

/-- Two actual native-current records from the same normalized field give the full raw current mean; no moment assumption is supplied. -/
theorem physical_two_current_mean (d r : ℕ) (j : Fin d)
    (a b c k : (Fin d → Fin (2^r)) → ℝ)
    (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1) :
    (nativeCurrentLaw d r j a b c k hz).expect (fun l =>
      (nativeCurrentLaw d r j a b c k hz).expect (pairedCurrentRaw l)) =
      8*siteMean (fun x => (spinorCurrentMean a b c k
        (periodicUnitShift d (2^r)) j x)^2) :=
  native_pairedCurrentRaw_mean d r j a b c k hz

/-- The same full raw return, including all address misses, has exact second moment 64M for every normalized supplied field. -/
theorem physical_two_current_second (d r : ℕ) (j : Fin d)
    (a b c k : (Fin d → Fin (2^r)) → ℝ)
    (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1) :
    (nativeCurrentLaw d r j a b c k hz).expect (fun l =>
      (nativeCurrentLaw d r j a b c k hz).expect (fun out => (pairedCurrentRaw l out)^2)) =
      64*(Fintype.card (Fin d → Fin (2^r)) : ℝ) :=
  native_pairedCurrentRaw_second d r j a b c k hz

/-- The actual two-copy full-register Born observations, including both fair-neighbor coins, have the complete current mean and second moment of the same raw return. -/
theorem physical_raw_current_moments (d r : ℕ) (j : Fin d)
    (a b c k : (Fin d → Fin (2^r)) → ℝ)
    (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1) :
    (independentPairLaw (nativeCurrentRawLaw d r j a b c k hz)
      (nativeCurrentRawLaw d r j a b c k hz)).expect (pairedCurrentPhysicalRaw d r) =
        8*siteMean (fun x => (spinorCurrentMean a b c k (periodicUnitShift d (2^r)) j x)^2) ∧
    (independentPairLaw (nativeCurrentRawLaw d r j a b c k hz)
      (nativeCurrentRawLaw d r j a b c k hz)).expect (fun z => (pairedCurrentPhysicalRaw d r z)^2) =
        64*(Fintype.card (Fin d → Fin (2^r)) : ℝ) :=
  ⟨pairedCurrentPhysicalRaw_mean d r j a b c k hz,
    pairedCurrentPhysicalRaw_second d r j a b c k hz⟩

/-- The two elementary words are selected by exactly the same two observed coins used by the actual raw current return. -/
theorem physical_raw_current_word_cost (d r : ℕ) (j : Fin d) (hr : 2≤r)
    (z : (Bool × Reg (registerWidth d r)) × (Bool × Reg (registerWidth d r))) :
    GateCount (paidNativeProgram (velocityWord d r j z.1.1))+
      GateCount (paidNativeProgram (velocityWord d r j z.2.1))=2*(15*(r-1)^2+5) ∧
    QueryCount (paidNativeProgram (velocityWord d r j z.1.1))+
      QueryCount (paidNativeProgram (velocityWord d r j z.2.1))=0 :=
  pairedCurrentPhysicalRaw_gates d r j hr z

end QatlibTests.SCWFNullComparatorComponents
