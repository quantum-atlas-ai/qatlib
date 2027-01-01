/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.FreshFlags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unitary membership and controlled diffusion on a full history register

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

/-- Membership-controlled write. The data are never overwritten. -/
def move (R : Record q C) (k : Fin q) (M : I → Bool) (x : C × I) :=
  (if M x.2 then R.write k x.1 else x.1, x.2)

/-- The update is its own inverse on the full basis. -/
theorem move_twice (R : Record q C) (k : Fin q) (M : I → Bool) :
    Function.Involutive (move R k M) := by
  rintro ⟨c,i⟩
  cases hi : M i <;> simp [move,hi,R.reverses k c]

variable [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]

/-- A single controlled XOR for the binary record, or a controlled swap for a clock. -/
def probe (R : Record q C) (k : Fin q) (M : I → Bool) := permMatrix (move R k M)

/-- Reflection only on histories that remain clear after this probe. -/
def reflectIf (R : Record q C) (k : Fin q) (ψ : QState I) :=
  controlledBlock (fun c => if R.enabled k c then diffuse ψ else 1)

/-- One coherent step. There is no intermediate measurement. -/
def step (R : Record q C) (k : Fin q) (M : I → Bool) (ψ : QState I) :=
  reflectIf R k ψ * probe R k M

/-- Unitarity is independent of whether the chosen record is economical. -/
theorem step_unitary (R : Record q C) (k : Fin q) (M : I → Bool)
    {ψ : QState I} (h : Normalized ψ) :
    step R k M ψ ∈ unitaryGroup (C × I) ℂ := by
  apply (unitaryGroup _ _).mul_mem _ (permMatrix_unitary (move_twice R k M))
  unfold reflectIf
  apply controlled
  intro c
  split
  · exact diffuse_unitary h
  · exact one_mem _

/-- Probe action at an arbitrary history, including unused bit patterns. -/
theorem probe_action (R : Record q C) (k : Fin q) (M : I → Bool)
    (v : QState (C × I)) (c : C) (i : I) :
    (probe R k M *ᵥ v) (c,i) = v (if M i then R.write k c else c,i) :=
  applyGate_permMatrix (move_twice R k M) v (c,i)

/-- For nonempty targets the query matrices at distinct steps really differ. -/
theorem probes_distinct (R : Record q C) {M : I → Bool} {i : I} (h : M i = true) :
    Function.Injective (fun k => probe R k M) := by
  intro k j e
  have he := congrArg (fun U => (U *ᵥ Ket (R.hit k,i)) (R.start,i)) e
  simp only [probe_action,h,ite_true,R.fresh,Ket,Prod.mk.injEq,and_true] at he
  by_contra hne
  have hj : R.hit j ≠ R.hit k := fun hh => hne (R.distinct hh).symm
  simp [hj] at he

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
