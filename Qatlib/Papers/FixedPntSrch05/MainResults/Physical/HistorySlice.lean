/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.RecordGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actions on the live and stopped slices of the history register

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

variable [DecidableEq C]

/-- Put a whole data vector at just one record value. -/
def pack (c : C) (v : QState I) : QState (C × I) :=
  fun x => if x.1 = c then v x.2 else 0

variable [Fintype C] [Fintype I] [DecidableEq I]

/-- On one slice the reflection is selected by that slice's label. -/
theorem reflect_slice (R : Record q C) (k : Fin q) (ψ v : QState I) (c : C) :
    reflectIf R k ψ *ᵥ pack c v =
       pack c ((if R.enabled k c then diffuse ψ else 1) *ᵥ v) := by
  funext x
  rcases x with ⟨a,i⟩
  rw [reflectIf,slice]
  by_cases he : a = c
  · subst a
    simp [pack]
  · simp [pack,he,mulVec_apply_eq_sum]

/-- The probe splits a live slice into the zero and one outcomes coherently. -/
theorem split_probe (R : Record q C) (k : Fin q) (M : I → Bool) (v : QState I) :
    probe R k M *ᵥ pack R.start v =
      pack R.start (keep M false v) + pack (R.hit k) (keep M true v) := by
  funext x
  rcases x with ⟨a,i⟩
  rw [probe_action]
  cases h : M i <;> simp [pack,keep,h,(R.reverses k).eq_iff,R.fresh]

/-- Previously verified answers are unaffected by every later probe. -/
theorem old_probe (R : Record q C) {k j : Fin q} (hj : j < k)
    (M : I → Bool) (v : QState I) :
    probe R k M *ᵥ pack (R.hit j) v = pack (R.hit j) v := by
  funext x
  rcases x with ⟨a,i⟩
  rw [probe_action]
  cases M i <;> simp [pack,(R.reverses k).eq_iff,R.fixed k j hj]

/-- Exactly the measured continuing update and the verified stop appear as
the two orthogonal slices after the complete coherent step. -/
theorem fork (R : Record q C) (k : Fin q) (M : I → Bool) (ψ v : QState I) :
    step R k M ψ *ᵥ pack R.start v =
      pack R.start (advance M ψ v) + pack (R.hit k) (keep M true v) := by
  rw [step,← mulVec_mulVec,split_probe,mulVec_add,reflect_slice,reflect_slice]
  simp [R.on_zero,R.off_hit k k le_rfl,advance]

/-- A stopped slice remains unchanged through both operations. -/
theorem stopped (R : Record q C) {k j : Fin q} (hj : j < k)
    (M : I → Bool) (ψ v : QState I) :
    step R k M ψ *ᵥ pack (R.hit j) v = pack (R.hit j) v := by
  rw [step,← mulVec_mulVec,old_probe R hj,reflect_slice]
  simp [R.off_hit k j hj.le]

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
