/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.FixedSchedule
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DeferredLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Read each flag at the end in the original iteration order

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

/-- Postselect the given flag outcomes in the indicated order. This is
the literal sequence of computational-basis measurements, with the
entire branch weight retained. -/
def reveal (w : Flags q) : List (Fin q) → QState (Flags q × I) → QState (Flags q × I)
  | [], v => v
  | k :: ks, v => reveal w ks (keep (fun x => x.1 k) (w k) v)

/-- Each measured bit fixes one coordinate. The projections commute even
on unreachable inputs. -/
theorem entry (w : Flags q) (ks : List (Fin q)) (v : QState (Flags q × I))
    (a : Flags q) (i : I) :
    reveal w ks v (a,i) = if ∀ k ∈ ks, a k = w k then v (a,i) else 0 := by
  induction ks generalizing v with
  | nil => simp [reveal]
  | cons k ks ih =>
    rw [reveal,ih]
    simp only [List.forall_mem_cons]
    by_cases h : a k = w k <;> simp [keep,h]

/-- The chronological list of q probes mentions every flag. -/
theorem includes (k : Fin q) : k ∈ schedule q q := by
  have h : k.val ∈ (schedule q q).map Fin.val := by
    rw [indices le_rfl]
    exact List.mem_range.mpr k.isLt
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  exact (Fin.ext he) ▸ hj

/-- After reading all flags in order, the unnormalized state is precisely
the corresponding coherent slice with that label still attached. -/
theorem ordered (w : Flags q) (v : QState (Flags q × I)) :
    reveal w (schedule q q) v = pack w (fun i => v (w,i)) := by
  funext x
  rcases x with ⟨a,i⟩
  rw [entry]
  have he : (∀ k ∈ schedule q q, a k = w k) ↔ a = w :=
    ⟨fun h => funext fun k => h k (includes k),by rintro rfl; simp⟩
  simp only [he]
  by_cases h : a = w <;> simp [pack,h]

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A known history label does not change any data probability. -/
theorem pack_weight (w : Flags q) (v : QState I) : total (pack w v) = total v := by
  rw [total,Fintype.sum_prod_type,Finset.sum_eq_single w]
  · simp [pack,total]
  · intro a _ ha
    simp [pack,ha]
  · simp

/-- Recover all stopping probabilities from this sequential terminal readout. -/
theorem recover_times (M : I → Bool) (ψ : QState I) (q : ℕ) :
    let v := circuit (flags q) M ψ q *ᵥ pack (flags q).start ψ
    total (reveal (flags q).start (schedule q q) v) = total (live M ψ q) ∧
      ∀ k, total (reveal ((flags q).hit k) (schedule q q) v) = total (halt M ψ k.val) := by
  dsimp only
  constructor
  · rw [ordered,pack_weight]
    exact congrArg total (remaining (flags q) M ψ)
  · intro k
    rw [ordered,pack_weight]
    exact congrArg total (recorded (flags q) M ψ k)

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
