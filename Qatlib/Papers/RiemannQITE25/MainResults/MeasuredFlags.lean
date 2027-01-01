/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabulary

@[expose] public section

/-!
# Measuring and resetting a computed conjunction

For a clean flag containing the AND of two controls, an X-basis
measurement erases the flag. The negative outcome induces a CZ on
the controls. Applying that CZ again removes the sign coherently,
even when the controls are in superposition. The outcome is retained
as classical data, and the work bit is reset to zero.

This gives a concrete instrument for the uncomputation in
arXiv:2504.01065v1, Section 3.1, and arXiv:2412.04554v2, Section V A.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction

/-- One outcome of measuring in the Hadamard basis, then preparing zero. -/
def measureReset (m : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun y z => if y then 0 else Hadamard m z

/-- Probability is conserved on an arbitrary qubit before conditioning. -/
theorem measure_reset_complete :
    ∑ m : Bool, star (measureReset m) * measureReset m = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hadamard_unitary
  rw [← h]
  ext i j
  simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, measureReset]

/-- A classical bit selects either no gates or CZ implemented with one CNOT. -/
def feedback {N : ℕ} (a b : Fin N) (m : Bool) : List (ReflectionGate N) :=
  if m then [.inl (b, Hadamard), .inr (a, b), .inl (b, Hadamard)] else []

/-- Distinct control wires suffice to make every feedback gate legal. -/
theorem feedback_legal {N : ℕ} (a b : Fin N) (hab : a ≠ b) (m : Bool) :
    reflectionLegal (feedback a b m) := by
  cases m <;> simp [feedback, reflectionLegal, reflectionGateLegal, hadamard_unitary, hab]

/-- The count is read from the selected list, including the empty branch. -/
theorem feedback_cost {N : ℕ} (a b : Fin N) (m : Bool) :
    cnots (feedback a b m) = if m then 1 else 0 := by
  cases m <;> rfl

private theorem z_on_bit (b : Bool) :
    ApplyGate PauliZ (Ket b) = (if b then (-1 : ℂ) else 1) • Ket b := by
  ext q
  cases b <;> cases q <;> simp [ApplyGate, Matrix.mulVec, dotProduct, PauliZ,
    Qatlib.Foundations.PureStateMath.Ket]

/-- The correction sign is negative exactly for a negative measurement
outcome with both controls set. -/
theorem feedback_action {N : ℕ} (a b : Fin N) (hab : a ≠ b) (m : Bool) (x : Reg N) :
    Run 1 (reflectionCompile (feedback a b m)) (Ket x) =
      (if m && (x a && x b) then (-1 : ℂ) else 1) • Ket x := by
  cases m
  · simp [feedback, reflectionCompile]
  simp only [feedback, Bool.true_and, ↓reduceIte, reflectionCompile, List.map_cons,
    List.map_nil, Run, reflectionGateMatrix]
  conv_lhs => rw [← multiWireState_ket b x]
  rw [multiWireState_single, multiWireState_cnot a b hab, multiWireState_single,
    ← applyGate_mul, ← applyGate_mul]
  cases h : x a
  · simp [hadamard_mul_self]
  · simp only [↓reduceIte, Bool.true_and,
      Qatlib.Concepts.GateVocabulary.GateVocab.hadamard_x_conjugation, z_on_bit,
      multiWireState_smul, multiWireState_ket]

/-- Branch operator of the measured uncomputation, including the correction. -/
def recover {N : ℕ} (a b t : Fin N) (m : Bool) : Matrix (Reg N) (Reg N) ℂ :=
  reflectionProgramMatrix (feedback a b m) * wireGate N t (measureReset m)

/-- A computed clean AND is erased with the same positive amplitude on
both outcomes, with no dependence on the input basis address. -/
theorem recover_clean {N : ℕ} (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t)
    (hbt : b ≠ t) (m : Bool) (x : Reg N) (hx : x t = false) :
    ApplyGate (recover a b t m)
      (Run 1 (reflectionCompile (sourceRelativeToffoliSteps a b t)) (Ket x)) =
        (Real.sqrt 2 : ℂ)⁻¹ • Ket x := by
  have hu := Function.update_eq_self t x
  rw [hx] at hu
  rw [sourceRelativeToffoliSteps_ket a b t hat hbt, hx]
  simp only [Bool.and_false, Bool.false_eq_true, Bool.false_xor, ↓reduceIte, one_smul]
  rw [recover, applyGate_mul, applyGate_wireGate_ket, Function.update_self,
    Function.update_idem, Function.update_idem, hu]
  simp only [measureReset, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte,
    zero_smul, add_zero]
  rw [← run_reflectionCompile, run_reflectionCompile_smul, feedback_action a b hab,
    Hadamard, Matrix.of_apply, smul_smul]
  split <;> simp

end Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
