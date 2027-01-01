/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.FlagWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Realizing each coherent query with a fresh wire and one ordinary call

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

/-- The state encountered by the probe at step i. -/
def before (i : Fin q) (M : I → Bool) (ψ : QState I) :=
  circuit (flags q) M ψ i.val *ᵥ pack (flags q).start ψ

/-- Every reached history has the current flag zero, whether the branch
will continue or an earlier positive test disabled its remaining steps. -/
theorem clean (i : Fin q) (M : I → Bool) (ψ : QState I)
    {w : Flags q} (hw : w i = true) (x : I) : before i M ψ (w,x) = 0 := by
  have he : w ≠ (flags q).start := by
    intro h
    rw [h] at hw
    contradiction
  rw [before,prefix_state _ _ _ i.isLt.le,Pi.add_apply,Finset.sum_apply]
  have ht (k : Fin q) (hk : k ∈ previous q i.val) : w ≠ (flags q).hit k := by
    have hl : k < i := (Finset.mem_filter.mp hk).2
    intro h
    rw [h] at hw
    change singletonFlag k i = true at hw
    simp [singletonFlag,hl.ne'] at hw
  rw [Finset.sum_eq_zero (fun k hk => by simp [pack,ht k hk])]
  simp [pack,he]

/-- On these inputs extracting the current wire realizes the clean flag
interface without increasing the dimension. -/
theorem blank_input (i : Fin q) (M : I → Bool) (ψ : QState I) :
    before i M ψ ∘ wire i = blank (fun x => before i M ψ (wire i (x,false))) := by
  funext x
  rcases x with ⟨⟨w,a⟩,b⟩
  cases b with
  | false => rfl
  | true => exact clean i M ψ (show Function.update w.val i true i = true by simp) a

/-- The wire permutation conjugates the full-history probe to the conditional
membership test on the extracted answer, even on a dirty input. -/
theorem ordinary (i : Fin q) (M : I → Bool) (v : QState (Flags q × I)) :
    (probe (flags q) i M *ᵥ v) ∘ wire i =
      testGate (fun y => running i y && M y.2) *ᵥ (v ∘ wire i) := by
  funext x
  change (probe (flags q) i M *ᵥ v) (wire i x) = _
  rw [show (probe (flags q) i M *ᵥ v) (wire i x) = v (move (flags q) i M (wire i x)) from
    applyGate_permMatrix (move_twice (flags q) i M) v _,rewritten]
  exact (applyGate_permMatrix (involution _) (v ∘ wire i) x).symm

/-- The full control tests the previous flags and the independent first ancilla. -/
def enable (i : Fin q) (y : Others i × (Bool × I)) := running i y && y.2.1

/-- One ordinary membership XOR on the data, at every step, realizes exactly
the probe used in the deferred algorithm on its full reachable prefix. -/
theorem single_call (i : Fin q) (M : I → Bool) (ψ : QState (Bool × I)) :
    let v := before i (select M) ψ
    oneCall (enable i) (fun y => M y.2.2) *ᵥ (v ∘ wire i) =
      (probe (flags q) i (select M) *ᵥ v) ∘ wire i := by
  dsimp only
  rw [ordinary,blank_input,one_query]
  simp only [enable,select,Bool.and_assoc]

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
