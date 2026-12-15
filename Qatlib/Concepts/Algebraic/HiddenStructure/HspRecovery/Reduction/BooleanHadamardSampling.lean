/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.BooleanHadamardFourierBridge
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Distinguisher.HiddenSubgroupSampling

@[expose] public section

/-!
# Boolean Hadamard subgroup sampling

This module identifies `HadamardN` with the Boolean Fourier gate in register coordinates and
specializes the hidden subgroup sampling circuit resources. For a hiding oracle, its
single-register outcome law is uniform on `booleanOrthogonal H` and zero outside it. See
[Simon1997] for the mathematical background.

## Main statements

* `hadamardN_eq_booleanFourierGate_submatrix`: identify the Boolean Fourier gate with the
  Hadamard transform.
* `hiddenSubgroupSamplingCircuit_boolean_resources`: one query, one counted gate, and circuit
  size two.
* `marginalProbLeft_hiddenSubgroupSampling_booleanReg_singleton`: the probability of an encoded
  register outcome.

## References

* [Simon, 1997][Simon1997]
-/

open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.WalkFind.UniformThree
open Qatlib.Concepts.HspRecovery.Distinguisher
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Concepts.PauliClifford.ExactRank

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralReadout.PhaseReadout Qatlib.Foundations.InstrumentCore.Measurement

namespace Qatlib.Concepts.HspRecovery.ReductionCore

open Matrix
open scoped Classical

/-- Reindexing both coordinates of the Boolean Fourier gate by `regBooleanEquiv` gives
`HadamardN`. -/
theorem hadamardN_eq_booleanFourierGate_submatrix (n : ℕ) :
    Qatlib.Foundations.PureStateMath.HadamardN n =
      (fourierGate (booleanCharacterEquiv n).toEquiv).submatrix
        (regBooleanEquiv n) (regBooleanEquiv n) := by
  ext y z
  simpa [fourierGate, booleanCharacterEquiv_apply] using
    congrArg (fun M => M y z) (hadamardN_eq_booleanFourier_submatrix n)

/-- The Boolean hidden subgroup sampling circuit has query count one, gate count one, and size
two in the circuit counting model. -/
theorem hiddenSubgroupSamplingCircuit_boolean_resources
    (n : ℕ) {R : Type*}
    [AddCommGroup R] [Fintype R] [DecidableEq R] :
    QueryCount
        (hiddenSubgroupSamplingCircuit (R := R) (booleanCharacterEquiv n).toEquiv) = 1 ∧
      GateCount
          (hiddenSubgroupSamplingCircuit (R := R) (booleanCharacterEquiv n).toEquiv) = 1 ∧
        Size
          (hiddenSubgroupSamplingCircuit (R := R) (booleanCharacterEquiv n).toEquiv) = 2 := by
  exact hiddenSubgroupSamplingCircuit_resources
    (R := R) (booleanCharacterEquiv n).toEquiv

/-- For a hiding oracle, an encoded register outcome has probability the reciprocal of the
character annihilator cardinality when it is orthogonal to `H`, and zero otherwise. -/
theorem marginalProbLeft_hiddenSubgroupSampling_booleanReg_singleton
    {n : ℕ} {R : Type*}
    [AddCommGroup R] [Fintype R] [DecidableEq R]
    (f : BooleanVec n → R) (H : AddSubgroup (BooleanVec n))
    (hf : HidesSubgroup f H) (y : Qatlib.Foundations.PureStateMath.Reg n) :
    MarginalProbLeft
        (Run (AddOracle f)
          (hiddenSubgroupSamplingCircuit (R := R) (booleanCharacterEquiv n).toEquiv)
          (TensorState (Uniform (BooleanVec n)) (Ket 0)))
        {regBooleanEquiv n y} =
      if regBooleanEquiv n y ∈ booleanOrthogonal H then
        1 / (Fintype.card (characterAnnihilator H) : ℝ)
      else 0 := by
  have h := marginalProbLeft_hiddenSubgroupSampling_singleton
    f H hf (booleanCharacterEquiv n).toEquiv
      (booleanCharacterEquiv n (regBooleanEquiv n y))
  have hlabel : (booleanCharacterEquiv n).toEquiv.symm
      (booleanCharacterEquiv n (regBooleanEquiv n y)) = regBooleanEquiv n y :=
    (booleanCharacterEquiv n).symm_apply_apply _
  rw [hlabel, booleanCharacterEquiv_mem_characterAnnihilator_iff] at h
  exact h

end Qatlib.Concepts.HspRecovery.ReductionCore
