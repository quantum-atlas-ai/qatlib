/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.SignedPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A different tradeoff with a binary membership oracle

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Papers.QuantumSearch05.MainResults
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
variable [Fintype I] [DecidableEq I] {U P : Matrix I I ℂ} {ψ : QState I}

namespace Phase

/-- An ordinary answer phase on a single wire. -/
def answer (I : Type) [DecidableEq I] (b : Bool) :=
  TensorGate (1 : Matrix I I ℂ) (shift b (Projector {true}))

/-- Two ordinary XOR calls with a fixed phase gate in between. -/
def binary (M : I → Bool) (b : Bool) := testGate M * answer I b * testGate M

/-- This different implementation uses one work qubit and pays for a
second binary query to uncompute. -/
theorem binary_unitary (M : I → Bool) (b : Bool) :
    binary M b ∈ unitaryGroup (I × Bool) ℂ :=
  (unitaryGroup _ _).mul_mem
    ((unitaryGroup _ _).mul_mem (test_unitary M)
      (tensorGate_unitary (one_mem _) (signed_unitary b (projector_isOrthogonalProjector _))))
    (test_unitary M)

/-- A shift acts pointwise on the membership predicate, for either sign. -/
theorem phase_mask (b : Bool) (M : I → Bool) (v : QState I) (i : I) :
    (shift b (Projector (marked M)) *ᵥ v) i =
      if M i then root b * v i else v i := by
  rw [affine _ (projector_isOrthogonalProjector _),add_mulVec,smul_mulVec,
    mark_action,one_mulVec]
  cases hi : M i <;> simp [keep,hi]
  ring

/-- The data register is untouched by the intermediate one-qubit phase. -/
theorem answer_entry (b : Bool) (v : QState (I × Bool)) (i : I) (c : Bool) :
    (answer I b *ᵥ v) (i,c) = if c then root b * v (i,c) else v (i,c) := by
  have he : marked (id : Bool → Bool) = {true} := by
    ext x
    simp [marked]
  rw [answer,← he,mulVec_apply_eq_sum,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simpa only [tensorGate_apply,one_apply_eq,one_mul,mulVec_apply_eq_sum,id_eq] using
      phase_mask b id (fun a => v (i,a)) c
  · intro j _ hj
    simp [tensorGate_apply,one_apply,hj.symm]
  · simp

/-- Exact phase action on every data amplitude, with the work bit restored.
The construction changes the query model and the cost of a phase call. -/
theorem uncomputed (M : I → Bool) (b : Bool) (v : QState I) :
    binary M b *ᵥ blank v = blank (shift b (Projector (marked M)) *ᵥ v) := by
  funext x
  rcases x with ⟨i,c⟩
  rw [binary,← mulVec_mulVec,← mulVec_mulVec,xor_action,answer_entry,measured]
  cases hi : M i <;> cases c <;> simp [blank,phase_mask,keep,hi]

end Phase

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
