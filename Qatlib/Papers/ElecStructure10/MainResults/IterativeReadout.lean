/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.KitaevReadout.HadamardTestBitLawSubgoalQuan

@[expose] public section

/-!
# Iterative molecular phase readout

[WhitfieldBiamonteAspuruGuzik2011], Section 5.1 and Figure 2, recycle one readout
qubit, starting with the least significant bit. We use the negative phase convention
of Eq. (8). A previously read bit is absorbed into the effective phase for subsequent
rounds. For an exact dyadic eigenphase this gives probability one on the correct
label, with a fixed-time controlled propagator call count of `2 ^ bits - 1`.
The input is a prepared eigenstate of the supplied propagator.
-/

set_option autoImplicit false

namespace Qatlib.Papers.ElecStructure10.MainResults

open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-- The identity branch and the propagator branch compose independently under a common control. -/
private theorem propagator_controlled_mul {I : Type} [Fintype I] [DecidableEq I]
    (U V : Matrix I I ℂ) :
    eigenphaseControlledGate I (U * V) =
      eigenphaseControlledGate I U * eigenphaseControlledGate I V := by
  ext ⟨i, b⟩ ⟨j, c⟩
  cases b <;> cases c <;>
    simp [eigenphaseControlledGate, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- A controlled power is implemented by exactly the same number of repeated
fixed-time controlled propagators, on both control branches. -/
theorem propagator_controlled_pow {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (k : ℕ) :
    eigenphaseControlledGate I (U ^ k) = eigenphaseControlledGate I U ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    ext ⟨i, b⟩ ⟨j, c⟩
    cases b <;> cases c <;> simp [eigenphaseControlledGate, Matrix.one_apply]
  | succ k ih => rw [pow_succ, propagator_controlled_mul, ih, pow_succ]

/-- A scalar on the controlled branch of the propagator is the single-qubit
counter-rotation `Sₖ` in Figure 2, applied after the unshifted controlled gate. -/
theorem counter_rotation_controlled {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (offset : ℝ) :
    eigenphaseControlledGate I (eigenPhase offset • U) =
      TensorGate (1 : Matrix I I ℂ) (Matrix.diagonal (fun b : Bool =>
        if b then eigenPhase offset else 1)) * eigenphaseControlledGate I U := by
  ext ⟨i, b⟩ ⟨j, c⟩
  cases b <;> cases c <;>
    simp [eigenphaseControlledGate, TensorGate, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Matrix.diagonal_apply]

/-- The controlled-propagator exponents in the order used by the iterative circuit. -/
def iterativeControlPowers : ℕ → List ℕ
  | 0 => []
  | n + 1 => 2 ^ n :: iterativeControlPowers n

/-- The number of calls to the fixed-time controlled propagator when each scheduled
power is implemented by repetition. -/
def iterativePropagatorCalls (n : ℕ) : ℕ := (iterativeControlPowers n).sum

/-- The `n` measured low bits update the sign convention by applying positive counter-rotations.
The branch for an output label uses its current low bit, then shifts the label right. -/
noncomputable def iterativeOutcomeMass : ℕ → ℝ → ℕ → ℝ
  | 0, _, output => if output = 0 then 1 else 0
  | n + 1, phase, output =>
      let bit := output % 2
      BornProb (hadamardTestBitState (eigenPhase ((2 : ℝ) ^ n * phase))) (bit == 1) *
        iterativeOutcomeMass n (phase + (bit : ℝ) / (2 : ℝ) ^ (n + 1)) (output / 2)

/-- Applying a powered propagator with the feed-forward phase on the controlled branch,
between two Hadamards, gives the stated ancilla amplitudes on a data eigenstate.
Here `offset` is the cumulative phase associated with the previously measured suffix. -/
theorem iterative_round_state {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (phase offset : ℝ) (n : ℕ)
    (hψ : U.mulVec ψ = eigenPhase phase • ψ) :
    ApplyGate (hadamardTestGate I
      (eigenPhase ((2 : ℝ) ^ n * offset) • U ^ (2 ^ n)))
      (TensorState ψ (Ket false)) =
      TensorState ψ (hadamardTestBitState (eigenPhase ((2 : ℝ) ^ n * (phase + offset)))) := by
  refine (hadamardTestBitLawSubgoal I
    (eigenPhase ((2 : ℝ) ^ n * offset) • U ^ (2 ^ n)) ψ
    ((2 : ℝ) ^ n * (phase + offset)) ?_).1
  rw [Matrix.smul_mulVec, mulVec_pow_of_eigen hψ, smul_smul]
  congr 1
  unfold eigenPhase
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The least significant bit of an exact dyadic label fixes the sign in the first round. -/
private theorem dyadic_round_eigenphase (n a : ℕ) :
    eigenPhase ((2 : ℝ) ^ n * (-(a : ℝ) / (2 : ℝ) ^ (n + 1))) =
      if a % 2 = 1 then -1 else 1 := by
  have ha : (a : ℂ) = 2 * ((a / 2 : ℕ) : ℂ) + ((a % 2 : ℕ) : ℂ) := by
    exact_mod_cast (show a = 2 * (a / 2) + a % 2 by omega)
  unfold eigenPhase
  rw [show (2 : ℝ) ^ n * (-(a : ℝ) / (2 : ℝ) ^ (n + 1)) = -(a : ℝ) / 2 by
    rw [pow_succ]
    field_simp]
  push_cast
  rw [ha, show ∀ q b : ℂ, 2 * Real.pi * Complex.I * (-(2 * q + b) / 2) =
      -(q * (2 * Real.pi * Complex.I)) - b * (Real.pi * Complex.I) by
    intro q b
    ring, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I]
  by_cases h : a % 2 = 1
  · simp [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  · have hzero : a % 2 = 0 := by omega
    simp [hzero]

/-- Removing the measured low bit leaves the dyadic phase of the remaining label. -/
private theorem dyadic_phase_after_bit (n a : ℕ) :
    -(a : ℝ) / (2 : ℝ) ^ (n + 1) + ((a % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) =
      -((a / 2 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  have ha : (a : ℝ) = 2 * ((a / 2 : ℕ) : ℝ) + ((a % 2 : ℕ) : ℝ) := by
    exact_mod_cast (show a = 2 * (a / 2) + a % 2 by omega)
  rw [ha, pow_succ]
  field_simp
  ring

/-- The adaptive branch law on a dyadic eigenphase is concentrated on the exact label.
The label bound also covers an empty register, whose only label is zero. -/
theorem iterative_dyadic_outcome_mass (n a output : ℕ) (ha : a < 2 ^ n) :
    iterativeOutcomeMass n (-(a : ℝ) / (2 : ℝ) ^ n) output = if output = a then 1 else 0 := by
  induction n generalizing a output with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [iterativeOutcomeMass, this]
  | succ n ih =>
    have hhalf : a / 2 < 2 ^ n := by
      rw [pow_succ] at ha
      omega
    rw [iterativeOutcomeMass, dyadic_round_eigenphase]
    by_cases hbit : output % 2 = a % 2
    · rw [hbit, dyadic_phase_after_bit]
      have heq : output / 2 = a / 2 ↔ output = a := by omega
      rw [ih _ _ hhalf]
      by_cases h : a % 2 = 1
      · norm_num [h, heq, hadamardTestBitState, BornProb]
      · have hzero : a % 2 = 0 := by omega
        norm_num [hzero, heq, hadamardTestBitState, BornProb]
    · have hne : output ≠ a := by omega
      by_cases h : a % 2 = 1
      · have ho : output % 2 = 0 := by omega
        simp [h, ho, hne, hadamardTestBitState, BornProb]
      · have hz : a % 2 = 0 := by omega
        have ho : output % 2 = 1 := by omega
        simp [hz, ho, hne, hadamardTestBitState, BornProb]

/-- The joint measurement mass along a branch of the adaptive circuit. The offset
starts at zero and is updated using the bit measured in the current branch. -/
noncomputable def iterativeCircuitMass {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) : ℕ → ℝ → ℕ → ℝ
  | 0, _, output => if output = 0 then 1 else 0
  | n + 1, offset, output =>
      let bit := output % 2
      let state := ApplyGate (hadamardTestGate I
        (eigenPhase ((2 : ℝ) ^ n * offset) • U ^ (2 ^ n))) (TensorState ψ (Ket false))
      MeasureProb state ((Finset.univ : Finset I) ×ˢ {bit == 1}) *
        iterativeCircuitMass U ψ n (offset + (bit : ℝ) / (2 : ℝ) ^ (n + 1)) (output / 2)

/-- On a normalized eigenstate, the measured circuit has the scalar branch law.
The data factor in each round is the same eigenstate, so it can be reused after readout. -/
theorem iterative_circuit_mass_eq {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (phase : ℝ) (hn : Normalized ψ)
    (hψ : U.mulVec ψ = eigenPhase phase • ψ) (n : ℕ) (offset : ℝ) (output : ℕ) :
    iterativeCircuitMass U ψ n offset output = iterativeOutcomeMass n (phase + offset) output := by
  induction n generalizing offset output with
  | zero => rfl
  | succ n ih =>
    rw [iterativeCircuitMass, iterativeOutcomeMass, iterative_round_state U ψ phase offset n hψ,
      measureProb_tensorState_right hn, ih, add_assoc]
    simp [MeasureProb]

/-- The one-qubit schedule uses one powered instruction for each output bit. -/
theorem iterative_powered_rounds (n : ℕ) : (iterativeControlPowers n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterativeControlPowers, ih]

/-- With repeated fixed-time propagation the `n` rounds use exactly `2 ^ n - 1` calls. -/
theorem iterative_propagator_calls (n : ℕ) : iterativePropagatorCalls n = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := Nat.two_pow_pos n
    simp only [iterativePropagatorCalls, iterativeControlPowers, List.sum_cons] at ih ⊢
    rw [ih, pow_succ]
    omega

/-- For a normalized eigenstate with exact dyadic phase, Section 5.1's iterative readout
recovers the label deterministically in `n` rounds and `2 ^ n - 1` fixed-time controlled calls. -/
theorem iterative_dyadic_readout {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (hn : Normalized ψ) (n : ℕ) (a : Fin (2 ^ n))
    (hψ : U.mulVec ψ = eigenPhase (-(a.val : ℝ) / (2 : ℝ) ^ n) • ψ) :
    (∀ output : ℕ, iterativeCircuitMass U ψ n 0 output = if output = a.val then 1 else 0) ∧
      (iterativeControlPowers n).length = n ∧ iterativePropagatorCalls n = 2 ^ n - 1 := by
  refine ⟨?_, iterative_powered_rounds n, iterative_propagator_calls n⟩
  intro output
  rw [iterative_circuit_mass_eq U ψ _ hn hψ, add_zero]
  exact iterative_dyadic_outcome_mass n a.val output a.isLt

end Qatlib.Papers.ElecStructure10.MainResults
