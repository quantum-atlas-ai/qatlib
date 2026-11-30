/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.AmplitudeSearch.RobustVerify.CheckedSchedule
import Mathlib.Logic.Equiv.Bool
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Witness-checked search and fresh majority on concrete registers -/

open scoped BigOperators
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

namespace QatlibTests.RobustVerifyRegression

/-- A uniform two-qubit test record with four amplitudes of modulus one half. -/
private noncomputable def noisyRecord : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 fun _ => (1 / 2 : ℝ)

/-- The concrete test really has positive error, namely one quarter. -/
private theorem noisy_record_error :
    (∑ i : Fin 4, (if decide (i ≠ 0) ≠ true then ‖noisyRecord i‖ ^ 2 else 0)) = 1 / 4 := by
  norm_num [Fin.sum_univ_succ, noisyRecord, Complex.norm_real]

/-- Seven fresh records give an exponential bound even on a genuinely noisy input. -/
example :
    (∑ x : Fin 7 → Fin 4,
      (if majority (fun i => decide (i ≠ 0)) x ≠ true
        then ‖freshState noisyRecord x‖ ^ 2 else 0)) ≤ (2 : ℝ) / 3 * (8 / 9) ^ 3 := by
  apply fresh_majority_error 3 _ true noisyRecord
  · have hs : ‖noisyRecord‖ ^ 2 = 1 := by
      norm_num [EuclideanSpace.norm_sq_eq, noisyRecord, Complex.norm_real]
    nlinarith [norm_nonneg noisyRecord]
  · rw [noisy_record_error]
    norm_num

/-- The workspace starts in the false basis record. -/
private noncomputable def seed : EuclideanSpace ℂ Bool := EuclideanSpace.single false 1

/-- The controlled checker copies the candidate into the record by a conditional permutation. -/
private noncomputable def check (i : Bool) :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  if i then LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ Equiv.boolNot
  else LinearIsometryEquiv.refl ℂ _

/-- A marked candidate among two, with a genuine reversible workspace, gives constant
verified success without passing the marked count to the schedule. -/
example : (1 : ℝ) / 8 ≤ meanAcceptedMass {true} seed check id := by
  apply mean_accepted_mass_ge {true} (by simp) seed (by simp [seed]) check id 0 (by norm_num)
  · intro i
    cases i <;> simp [check, seed, Equiv.boolNot, PiLp.single_apply]
  · simp

/-- The measured candidate is accepted only when the witness constructor supplies a value. -/
example :
    verifyCandidate (fun b : Bool => if b then some (7 : ℕ) else none) false = none ∧
      checkSmall (fun b : Bool => if b then some (7 : ℕ) else none) [true] =
        some (true, 7) := by
  decide

/-- The empty candidate type has a genuine no-candidate branch. -/
example : checkSmall (I := Fin 0) (W := ℕ) (fun i => Fin.elim0 i) [] = none :=
  check_small_empty _

/-- The forward and inverse counts are separately nonzero in a run with actual iterations. -/
example : (attemptCalls 3 2).forward = 14 ∧ (attemptCalls 3 2).inverse = 14 ∧
    (attemptCalls 3 2).witness = 1 := by
  decide

#print axioms fresh_majority_error
#print axioms parallel_check_unitary
#print axioms majority_phase_error_sq
#print axioms noisy_iterate_dist_le
#print axioms mean_accepted_mass_parallel
#print axioms verified_retry_failure
#print axioms grover_retry_failure
#print axioms attempt_calls_sum_le

end QatlibTests.RobustVerifyRegression
