/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CompiledProbe
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DeferredLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# End-to-end delayed circuit, using only ordinary binary queries

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I C : Type} {q n : ℕ}

namespace Deferred

variable [Fintype I] [DecidableEq I]

/-- Every prefix of the compiled word is unitary on arbitrary states. -/
theorem always_unitary (M : I → Bool) {φ : QState (Bool × I)} (h : Normalized φ)
    (hn : n ≤ q) : implementation q M φ n ∈ unitaryGroup (Flags q × (Bool × I)) ℂ := by
  induction n with
  | zero => exact one_mem _
  | succ n ih =>
    have hn' : n < q := hn
    have hu : reflectIf (flags q) ⟨n,hn'⟩ φ ∈ unitaryGroup (Flags q × (Bool × I)) ℂ := by
      unfold reflectIf
      refine controlled ?_
      intro w
      split
      · exact diffuse_unitary h
      · exact one_mem _
    unfold implementation
    rw [schedule,dite_eq_left hn',List.foldl_append]
    exact (unitaryGroup _ _).mul_mem hu
      ((unitaryGroup _ _).mul_mem (compiled_unitary _ _) (ih hn'.le))

/-- Initial state with zero flags obtained by the ancilla and data preparations. -/
def start (q : ℕ) (r : ℝ) (U : Matrix I I ℂ) :=
  TensorGate (1 : Matrix (Flags q) (Flags q) ℂ) (TensorGate (tilt r) U)

/-- Preparation and all unmeasured steps comprise a single unitary. -/
def complete (q : ℕ) (M : I → Bool) (r : ℝ) (U : Matrix I I ℂ) (i : I) :=
  implementation q M (joint (coin r) (ApplyGate U (Ket i))) q * start q r U

/-- The actual starting state has the all-zero record. -/
theorem prepare_all (q : ℕ) (r : ℝ) (U : Matrix I I ℂ) (i : I) :
    start q r U *ᵥ Ket ((flags q).start,false,i) =
      pack (flags q).start (joint (coin r) (ApplyGate U (Ket i))) := by
  change ApplyGate _ _ = _
  rw [start,← tensorState_ket_ket,← tensorState_ket_ket,applyGate_tensorGate,
    applyGate_tensorGate,tilt_input]
  funext x
  rcases x with ⟨w,b,j⟩
  simp [ApplyGate,TensorState,Ket,joint,pack,ite_mul]

/-- The one final measurement on this circuit agrees with the measured
implementation for both possible readouts and every bias. -/
theorem full (q : ℕ) (M : I → Bool) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ) (i : I) :
    complete q M r U i ∈ unitaryGroup (Flags q × (Bool × I)) ℂ ∧
    (schedule q q).length = q ∧ Fintype.card (Flags q × Bool) = 2^(q+1) ∧
    ∀ b, mass (fun x => M x.2.2) b (complete q M r U i *ᵥ Ket ((flags q).start,false,i)) =
      experiment M r U i q b := by
  have h := normalized (coin_unit hr) (normalized_applyGate hu (normalized_ket i))
  refine ⟨(unitaryGroup _ _).mul_mem (always_unitary M h le_rfl)
    (tensorGate_unitary (one_mem _) (tensorGate_unitary (tilt_unitary hr) hu)),
    scheduled q,dimension q,fun b => ?_⟩
  rw [complete,← mulVec_mulVec,prepare_all,correct _ _ le_rfl]
  exact identical (flags q) M hr hu i b

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
