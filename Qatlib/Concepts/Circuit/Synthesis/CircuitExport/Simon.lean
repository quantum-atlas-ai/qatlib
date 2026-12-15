/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Programs
public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Semantics
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.CountedSimonDecoder

@[expose] public section

/-! Link the open Simon sampler to the Qatlib Fourier sampling circuit on Boolean vectors. -/

namespace Qatlib.Concepts.CircuitExport

open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.HspRecovery.CyclicRecovery Qatlib.Concepts.HspRecovery.Distinguisher
open Qatlib.Concepts.WalkFind.UniformThree Qatlib.Concepts.WalkFind.UniformThree.FiniteAbelian
open Qatlib.Concepts.WalshMoment.Forrelation
open scoped Classical

/-- Read the source address and answer wires as vectors over the Boolean field. -/
def simonBasis (n m : Nat) : Reg (n + m) ≃ BooleanVec n × BooleanVec m :=
  (splitRegister n m).trans (Equiv.prodCongr (regBooleanEquiv n) (regBooleanEquiv m))

/-- Use any Boolean address-and-answer operator for the Simon slot. -/
noncomputable def simonBinding {n m : Nat}
    (U : Matrix (BooleanVec n × BooleanVec m) (BooleanVec n × BooleanVec m) ℂ) :
    Bindings [simonSlot n m] := singleBinding (slot := simonSlot n m) (inBasis (simonBasis n m) U)

/-- A placed address Hadamard becomes the relabelled Hadamard tensored with the answer identity. -/
private theorem place_simon_input (n m : Nat) :
    (inputView n m).place (HadamardN n) = inBasis (simonBasis n m)
      (TensorGate (relabelGate (regBooleanEquiv n) (HadamardN n)) 1) := by
  rw [place_input]
  ext row col
  change HadamardN n (splitRegister n m row).1 (splitRegister n m col).1 *
    (1 : Operator m) (splitRegister n m row).2 (splitRegister n m col).2 =
    relabelGate (regBooleanEquiv n) (HadamardN n) (simonBasis n m row).1 (simonBasis n m col).1 *
      (1 : Matrix (BooleanVec m) (BooleanVec m) ℂ) (simonBasis n m row).2 (simonBasis n m col).2
  simp [simonBasis, relabelGate, Matrix.one_apply]

/-- The generated sampler applies the two address Hadamard layers around any bound operator. -/
theorem simon_matrix (n m : Nat)
    (U : Matrix (BooleanVec n × BooleanVec m) (BooleanVec n × BooleanVec m) ℂ) :
    let H := TensorGate (relabelGate (regBooleanEquiv n) (HadamardN n))
      (1 : Matrix (BooleanVec m) (BooleanVec m) ℂ)
    (simon n m).matrix (simonBinding U) = inBasis (simonBasis n m) (H * U * H) := by
  simp only [simon, Circuit.ofList, Circuit.matrix, one_mul]
  change (inputView n m).place _ * (View.full (n + m)).place (inBasis (simonBasis n m) U) *
    (inputView n m).place _ = _
  simp only [View.place_full, place_simon_input, ← map_mul]

/-- For any Boolean additive oracle, the sampler agrees on every state with the Qatlib circuit
that supplies the Simon sampling distribution. -/
theorem simon_run {n m : Nat} (f : BooleanVec n → BooleanVec m)
    (ψ : QState (BooleanVec n × BooleanVec m)) :
    ApplyGate ((simon n m).matrix (simonBinding (AddOracle f))) (ψ ∘ simonBasis n m) =
      (Qatlib.Foundations.QueryWordCore.Circuit.Run (AddOracle f) (simonPreparedCircuit n) ψ) ∘
        simonBasis n m := by
  rw [simon_matrix, apply_gate_in_basis]
  congr 1
  have fourier : relabelGate (regBooleanEquiv n) (HadamardN n) =
      fourierGate (booleanCharacterEquiv n).toEquiv := by
    rw [hadamardN_eq_booleanFourierGate_submatrix]
    ext row col
    simp [relabelGate]
  simp only [simonPreparedCircuit, hiddenSubgroupSamplingCircuit,
    Qatlib.Foundations.QueryWordCore.Circuit.run_gate, Qatlib.Foundations.QueryWordCore.Circuit.run_query,
    Qatlib.Foundations.QueryWordCore.Circuit.run_nil, applyGate_mul, fourier]

end Qatlib.Concepts.CircuitExport
