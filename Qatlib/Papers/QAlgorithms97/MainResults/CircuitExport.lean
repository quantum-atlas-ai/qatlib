/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Programs
public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Semantics
public import Qatlib.Papers.QAlgorithms97.MainResults.DeutschJozsa

@[expose] public section

/-! The generated Deutsch–Jozsa circuit implements the Qatlib query word with answer preparation. -/

namespace Qatlib.Papers.QAlgorithms97.MainResults.CircuitExport

open Qatlib.Concepts.CircuitExport
open Matrix Qatlib.Foundations.PureStateMath Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Papers.QAlgorithms97.MainResults.DeutschJozsa
open scoped Classical

/-- Use any address-and-answer operator as the open Deutsch–Jozsa slot. -/
noncomputable def djBinding {n : Nat} (U : Matrix (Reg n × Bool) (Reg n × Bool) ℂ) :
    Bindings [djSlot n] := singleBinding (slot := djSlot n) (inBasis (splitBit n) U)

/-- Interpret the generated program in the product basis, for every oracle and input state. -/
theorem deutsch_jozsa_matrix (n : Nat) (U : Matrix (Reg n × Bool) (Reg n × Bool) ℂ) :
    (deutschJozsa n).matrix (djBinding U) = inBasis (splitBit n)
      (LiftGate (HadamardN n) * U * LiftGate (HadamardN n) *
        TensorGate 1 Hadamard * TensorGate 1 PauliX) := by
  simp only [deutschJozsa, Circuit.ofList, Circuit.matrix, one_mul]
  change ((inputView n 1).place (HadamardN n) * (View.full (n + 1)).place (inBasis (splitBit n) U) *
      (inputView n 1).place (HadamardN n) * (View.single (Fin.last n)).place (tensorPower 1 Hadamard) *
      (View.single (Fin.last n)).place (tensorPower 1 PauliX)) = _
  simp only [View.place_full, place_input_bit, place_answer_bit, ← map_mul, LiftGate]

/-- For an XOR binding, the initialized answer stays in the minus state and the address equals
the Qatlib state used for the constant and balanced readout rules. -/
theorem deutsch_jozsa_correct {n : Nat} (f : Reg n → Bool) :
    ApplyGate ((deutschJozsa n).matrix (djBinding (BitOracleOn f)))
      (Ket (ZeroStr n, false) ∘ splitBit n) = TensorState (djFinalState f) Minus ∘ splitBit n := by
  rw [deutsch_jozsa_matrix, apply_gate_in_basis]
  congr 1
  rw [applyGate_mul, applyGate_mul, applyGate_mul, applyGate_mul, ← tensorState_ket_ket]
  rw [applyGate_tensorGate, applyGate_one, applyGate_pauliX_ket]
  simp only [applyGate_tensorGate, applyGate_one, Bool.not_false, applyGate_hadamard_ket_true]
  exact (dj_circuit_run f).1

end Qatlib.Papers.QAlgorithms97.MainResults.CircuitExport
