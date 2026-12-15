/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

/-!
# Checking a unitary with two phase queries

[ExpSpeedup10], Section II.A, Eqs. (4)–(6). Start in the all-zero register,
apply the Hadamard layer, query f, apply U, query g, and apply a final
Hadamard layer before the zero-outcome test. Each phase oracle call is
charged once. The gate complexity of implementing U is separate.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.ExpSpeedup10.CheckingCircuit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open scoped BigOperators

/-- A matrix gate or a phase query to one of the two black boxes. -/
abbrev CheckingStep (n : ℕ) := Matrix (Reg n) (Reg n) ℂ ⊕ Bool

/-- The chronological unitary-checking word. False queries f and true queries g. -/
def checkingWord {n : ℕ} (U : Matrix (Reg n) (Reg n) ℂ) : List (CheckingStep n) :=
  [.inl (HadamardN n), .inr false, .inl U, .inr true, .inl (HadamardN n)]

/-- Execute a matrix instruction or call the designated phase oracle. -/
def executeStep {n : ℕ} (f g : Reg n → Bool) (ψ : QState (Reg n)) :
    CheckingStep n → QState (Reg n)
  | .inl U => ApplyGate U ψ
  | .inr false => ApplyGate (PhaseOracle f) ψ
  | .inr true => ApplyGate (PhaseOracle g) ψ

/-- The zero-output Born probability of the checking circuit. -/
def checkProbability {n : ℕ} (U : Matrix (Reg n) (Reg n) ℂ) (f g : Reg n → Bool) : ℝ :=
  BornProb ((checkingWord U).foldl (executeStep f g) (Ket (ZeroStr n))) (ZeroStr n)

/-- Source sign-state amplitudes on the computational register. -/
def signState {n : ℕ} (f : Reg n → Bool) : QState (Reg n) :=
  ApplyGate (PhaseOracle f) (Uniform (Reg n))

/-- The last Hadamard measures the overlap with the g-sign state as in Eq. (6). -/
theorem check_probability_overlap {n : ℕ} (U : Matrix (Reg n) (Reg n) ℂ)
    (f g : Reg n → Bool) :
    checkProbability U f g =
      ‖∑ x : Reg n, star (signState g x) * (∑ y : Reg n, U x y * signState f y)‖ ^ 2 := by
  simp only [checkProbability, checkingWord, List.foldl_cons, List.foldl_nil, executeStep,
    applyGate_hadamardN_ket_zero, BornProb]
  apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
  change (∑ x : Reg n, HadamardN n (ZeroStr n) x *
    ApplyGate (PhaseOracle g) (ApplyGate U (signState f)) x) = _
  apply Finset.sum_congr rfl
  intro x _
  have hinit : ((Real.sqrt 2 : ℂ)⁻¹) ^ n = Uniform (Reg n) x := by
    have h := congrFun (applyGate_hadamardN_ket_zero n) x
    change (HadamardN n).mulVec (Ket (ZeroStr n)) x = Uniform (Reg n) x at h
    rw [hadamardN_mulVec_ket_zero] at h
    exact h
  rw [hadamardN_apply_zero_left, hinit, applyGate_phaseOracle]
  have hsign : Uniform (Reg n) x * (if g x then (-1 : ℂ) else 1) = star (signState g x) := by
    cases h : g x <;>
      simp [signState, applyGate_phaseOracle, Uniform, h]
  rw [← mul_assoc, hsign]
  rfl

/-- In the paper's phase-oracle model the executed word queries each of f and g exactly once. -/
theorem phase_query_count {n : ℕ} (U : Matrix (Reg n) (Reg n) ℂ) :
    ((checkingWord U).filterMap (fun
      | .inl _ => none
      | .inr which => some which)) = [false, true] := rfl

end Qatlib.Papers.ExpSpeedup10.CheckingCircuit
