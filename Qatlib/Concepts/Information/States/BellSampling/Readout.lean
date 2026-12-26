/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.ProgramKit

@[expose] public section

/-!
# Bell readout on two registers

The first and second strings of an outcome are respectively the phase and flip
labels. The two matrix instructions are parallel layers of pairwise CNOTs and
Hadamards on the controls. The formula uses the real representative Z^z X^x.
Replacing that representative by a unit scalar multiple preserves the probability.
-/

noncomputable section

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.ProgramKit

namespace Qatlib.Concepts.BellSampling

/-- Phase bits followed by flip bits. -/
abbrev Label (n : ℕ) := Reg n × Reg n

variable {n : ℕ}

/-- Apply parallel controlled flips from the first register to the second. -/
def pairFlip (r : Label n) : Label n := (r.1, fun i => r.2 i ^^ r.1 i)

/-- Parallel controlled flips undo themselves. -/
theorem pairFlip_involutive (n : ℕ) : Function.Involutive (pairFlip (n := n)) := by
  intro r
  ext i
  · rfl
  · simp [pairFlip]

/-- The two coherent layers followed by measurement of both registers. -/
def readout (n : ℕ) : Program (Label n) (Label n) where
  word := [.gate (permMatrix pairFlip), .gate (TensorGate (HadamardN n) 1)]
  unitary := by
    simp only [isUnitaryCircuit_gate, isUnitaryCircuit_nil, and_true]
    exact ⟨permMatrix_unitary (pairFlip_involutive n),
      tensorGate_unitary (hadamardN_unitary n) (Submonoid.one_mem _)⟩
  decode := id

/-- Two matrix layers and no oracle queries. -/
theorem readout_counts (n : ℕ) : (readout n).queries = 0 ∧ (readout n).gates = 2 :=
  ⟨rfl, rfl⟩

/-- On an arbitrary product input the CNOT layer selects the shifted second string. -/
theorem readout_amplitude (ψ φ : QState (Reg n)) (r : Label n) :
    (readout n).run 1 (TensorState ψ φ) r =
      ∑ y : Reg n, HadamardN n r.1 y * ψ y * φ (fun i => y i ^^ r.2 i) := by
  change ApplyGate (TensorGate (HadamardN n) 1)
    (ApplyGate (permMatrix pairFlip) (TensorState ψ φ)) r = _
  rw [show ∀ v : QState (Label n), ApplyGate (TensorGate (HadamardN n) 1) v r =
      ∑ y : Reg n, HadamardN n r.1 y * v (y, r.2) from by
    intro v
    simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, TensorGate,
      Matrix.one_apply]]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [applyGate_permMatrix (pairFlip_involutive n)]
  simp [pairFlip, TensorState, Bool.xor_comm, mul_assoc]

/-- A signed permutation in the real Pauli convention. -/
def pauli (r : Label n) (ψ : QState (Reg n)) : QState (Reg n) :=
  fun y => (∏ i, if r.1 i && y i then (-1 : ℂ) else 1) *
    ψ (fun i => y i ^^ r.2 i)

/-- The Bell outcome law for a pair of fresh copies. -/
def law (ψ : QState (Reg n)) : Label n → ℝ :=
  (readout n).prob 1 (TensorState ψ ψ)

/-- The measured word supplies the normalized law. -/
theorem sum_law {ψ : QState (Reg n)} (hψ : Normalized ψ) : ∑ r, law ψ r = 1 :=
  (readout n).sum_prob (Submonoid.one_mem _) (normalized_tensorState hψ hψ)

/-- Bell sampling probes a Pauli overlap with the conjugated state, including its phase. -/
theorem readout_overlap (ψ φ : QState (Reg n)) (r : Label n) :
    star ((readout n).run 1 (TensorState ψ φ) r) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ n * Inner ψ (pauli r (star φ)) := by
  rw [readout_amplitude, inner_apply, Finset.mul_sum, star_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hadamardN_apply]
  simp [pauli, apply_ite, mul_comm, mul_left_comm, mul_assoc]

/-- Exact Born probability for every Bell outcome of any pure input state. -/
theorem law_eq_overlap (ψ : QState (Reg n)) (r : Label n) :
    law ψ r = ‖Inner ψ (pauli r (star ψ))‖ ^ 2 / (2 : ℝ) ^ n := by
  rw [law, Program.prob_of_decode_eq_id _ rfl, BornProb, ← norm_star, readout_overlap,
    norm_mul, mul_pow, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), pow_right_comm, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [inv_pow, div_eq_mul_inv, mul_comm]

end Qatlib.Concepts.BellSampling
