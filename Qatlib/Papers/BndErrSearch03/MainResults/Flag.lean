/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Experiment

@[expose] public section

/-!
# Writing the updated decision bit reversibly

The extra qubit on page 5 of [HoyerMoscaDeWolf2003] is written by a
fixed permutation. The old flag and the entire previous workspace are
retained, so erasing a false positive never erases its record.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {X I W Y Z : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

variable {R : Type} [Fintype R] [DecidableEq R]

/-- XOR the Boolean readout of a basis label into a designated bit. -/
def writeBit (f : R → Bool) (r : R × Bool) : R × Bool := (r.1, r.2 ^^ f r.1)

omit [Fintype R] [DecidableEq R] in
/-- Writing a Boolean readout by XOR is its own inverse. -/
theorem writeBit_involutive (f : R → Bool) : Function.Involutive (writeBit f) := by
  rintro ⟨r,b⟩
  simp [writeBit]

/-- Run a unitary on the data and write its answer into a fresh bit by XOR. -/
def writeGate (f : R → Bool) (U : Gate R) : Gate (R × Bool) :=
  permMatrix (writeBit f) * TensorGate U (1 : Gate Bool)

/-- On a blank answer bit the new basis amplitude vanishes unless the bit
agrees with the readout. In the matching case it equals the original amplitude. -/
theorem write_entry (f : R → Bool) (U : Gate R) (r z : R) (b : Bool) :
    writeGate f U (r,b) (z,false) = if b = f r then U r z else 0 := by
  rw [← applyGate_eq_mulVec_ket (writeGate f U) (z,false) (r,b), writeGate, applyGate_mul,
    applyGate_permMatrix (writeBit_involutive f), applyGate_eq_mulVec_ket]
  simp only [writeBit, tensorGate_apply, Matrix.one_apply]
  cases b <;> cases f r <;> simp

namespace Experiment

variable (P : Experiment V Y)

/-- Retain the measured label and explicitly allocate a new output qubit. -/
def write (f : Y → Bool) : Experiment V (Y × Bool) where
  Record := P.Record × Bool
  seed := (P.seed,false)
  run := fun x => writeGate (f ∘ P.read) (P.run x)
  read := fun r => (P.read r.1, r.2)
  calls := P.calls
  circuit := by
    have hu := P.circuit.tensor (.free (1 : Gate Bool) (unitaryGroup Bool ℂ).one_mem)
    have hh := (Uses.free (V := V) _ (permMatrix_unitary (writeBit_involutive (f ∘ P.read)))).mul hu
    simpa only [zero_add, Nat.add_zero] using! hh

/-- Measuring the appended qubit together with the old record is equivalent
to reading the specified deterministic bit of that record. -/
theorem write_prob (x : X) (f : Y → Bool) (g : Y × Bool → Bool) :
    (P.write f).prob x g = P.prob x (fun y => g (y, f y)) := by
  change (∑ r : P.Record × Bool, if g (P.read r.1, r.2) then
      ‖writeGate (f ∘ P.read) (P.run x) r (P.seed,false)‖ ^ 2 else 0) =
    ∑ r : P.Record, if g (P.read r, f (P.read r)) then ‖P.run x r P.seed‖ ^ 2 else 0
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fintype.sum_bool, write_entry, Function.comp_apply]
  by_cases h : f (P.read r) <;> simp [h]

end Experiment

end Qatlib.Papers.BndErrSearch03.MainResults.Search
