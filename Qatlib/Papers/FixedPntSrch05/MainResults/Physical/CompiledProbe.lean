/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.FreshOracle
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.FixedSchedule
public import Qatlib.Foundations.Information.States.PureStateMath.BitCarriers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A unitary single-query implementation on the original register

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

open BitCarriers

/-- A basis reindexing only changes the labels used in the input and output sums. -/
theorem wiring [Fintype I] [Fintype C] (e : I ≃ C) (U : Matrix I I ℂ)
    (v : QState C) :
    (reindexMatrix e U *ᵥ v) ∘ e = U *ᵥ (v ∘ e) := by
  funext i
  simp only [Function.comp_apply,mulVec_apply_eq_sum,reindexMatrix_apply,
    Equiv.symm_apply_apply]
  exact (Fintype.sum_equiv e _ _ fun j => by simp).symm

variable [Fintype I] [DecidableEq I]

/-- A single XOR bracketed by two masked basis changes on the selected bit. -/
def compiledProbe (i : Fin q) (M : I → Bool) :=
  reindexMatrix (wire i) (oneCall (enable i) (fun y => M y.2.2))

/-- No postselection is needed to make the implementation unitary. -/
theorem compiled_unitary (i : Fin q) (M : I → Bool) :
    compiledProbe i M ∈ unitaryGroup (Flags q × (Bool × I)) ℂ :=
  reindexMatrix_mem_unitaryGroup _ (one_unitary _ _)

/-- The compiled probe and the ideal controlled query agree on every
prefix arising from the prescribed clean initialization. -/
theorem compiled_eq (i : Fin q) (M : I → Bool) (ψ : QState (Bool × I)) :
    let v := before i (select M) ψ
    compiledProbe i M *ᵥ v = probe (flags q) i (select M) *ᵥ v := by
  dsimp only
  have he := wiring (wire i) (oneCall (enable i) (fun y => M y.2.2))
    (before i (select M) ψ)
  rw [single_call i M ψ] at he
  funext x
  obtain ⟨a,rfl⟩ := (wire i).surjective x
  exact congrFun he a

/-- Ordered compilation of all queries in the deferred circuit. -/
def implementation (q : ℕ) (M : I → Bool) (ψ : QState (Bool × I)) (n : ℕ) :=
  (schedule q n).foldl (fun U i => reflectIf (flags q) i ψ * (compiledProbe i M * U)) 1

/-- At each depth up to q, the circuit with ordinary queries gives the
same clean-start amplitudes as the ideal circuit. -/
theorem correct (M : I → Bool) (ψ : QState (Bool × I)) (hn : n ≤ q) :
    implementation q M ψ n *ᵥ pack (flags q).start ψ =
      circuit (flags q) (select M) ψ n *ᵥ pack (flags q).start ψ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < q := hn
    have hs : implementation q M ψ (n+1) = reflectIf (flags q) ⟨n,h⟩ ψ *
        (compiledProbe ⟨n,h⟩ M * implementation q M ψ n) := by
      unfold implementation
      rw [schedule,dite_eq_left h,List.foldl_append]
      rfl
    rw [hs,circuit,dite_eq_left h,step,Matrix.mul_assoc,← mulVec_mulVec,← mulVec_mulVec,
      ih h.le,← mulVec_mulVec,← mulVec_mulVec]
    exact congrArg (_ *ᵥ ·) (compiled_eq (⟨n,h⟩ : Fin q) M ψ)

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
