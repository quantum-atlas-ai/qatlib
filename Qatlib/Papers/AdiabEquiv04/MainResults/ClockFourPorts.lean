/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockFinitePorts
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockRepeatCopy

@[expose] public section

/-!
# Place the native repeat loop in a larger tape layout

The copy ports and the counter must occupy four different addresses.
The remaining tapes retain their contents.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.ClockTape

/-- Split one tape address from the other available addresses. -/
def oneOrder {K : Type} [DecidableEq K] (p : K) : K ≃ Unit ⊕ {k : K // k ≠ p} where
  toFun k := if h : k = p then .inl () else .inr ⟨k, h⟩
  invFun := Sum.elim (fun _ => p) Subtype.val
  left_inv k := by
    by_cases h : k = p <;> simp [h]
  right_inv y := by
    cases y with
    | inl u => cases u; simp
    | inr k => simp [k.property]

/-- Separate the copier ports and the counter, retaining every other tape. -/
def fourOrder {K : Type} [DecidableEq K] (p : Fin 3 → K) (hp : Function.Injective p)
    (count : Unused p) : K ≃ ClockRepeat.Tape ⊕ {k : Unused p // k ≠ count} :=
  (threeOrder p hp).trans <|
    (Equiv.sumCongr (Equiv.refl (Fin 3)) (oneOrder count)).trans (Equiv.sumAssoc _ _ _).symm

/-- Map a repeat port to its physical tape address. -/
def repeatPort {K : Type} [DecidableEq K] (p : Fin 3 → K) (count : Unused p) :
    ClockRepeat.Tape → K :=
  Sum.elim p (fun _ => count.val)

/-- The four selected ports are given by the inverse tape embedding. -/
theorem four_order_symm {K : Type} [DecidableEq K] (p : Fin 3 → K) (hp : Function.Injective p)
    (count : Unused p) (i : ClockRepeat.Tape) :
    (fourOrder p hp count).symm (.inl i) = repeatPort p count i := by
  cases i <;> rfl

/-- On the complement the four-port embedding reads the unchanged spectator tape. -/
theorem four_order_extra {K : Type} [DecidableEq K] (p : Fin 3 → K) (hp : Function.Injective p)
    (count : Unused p) (k : {k : Unused p // k ≠ count}) :
    (fourOrder p hp count).symm (.inr k) = k.val.val := rfl

/-- The selected address and its complement are decidably distinguished. -/
theorem one_order_apply {K : Type} [DecidableEq K] (p k : K) :
    oneOrder p k = if h : k = p then .inl () else .inr ⟨k, h⟩ := rfl

/-- The repeat embedding overwrites exactly its copying ports and its counter. -/
theorem tapes_four {K A : Type} [DecidableEq K] (p : Fin 3 → K) (hp : Function.Injective p)
    (count : Unused p) (localTapes : ClockRepeat.Tape → List A) (extra : K → List A) :
    tapes id (fourOrder p hp count) localTapes (fun k => extra k.val.val) =
      overlay p (fun i => localTapes (.inl i))
        (fun k => if k = count.val then localTapes (.inr ()) else extra k) := by
  rw [← tapes_three p hp]
  funext i
  obtain ⟨j, rfl⟩ := (threeOrder p hp).symm.surjective i
  cases j with
  | inl j =>
    simp [tapes, fourOrder, Equiv.sumCongr_apply]
  | inr j =>
    have he : j.val = count.val ↔ j = count := Subtype.ext_iff.symm
    by_cases h : j = count <;> simp [tapes, fourOrder, Equiv.sumCongr_apply, one_order_apply, he, h]

end Qatlib.Papers.AdiabEquiv04.MainResults.ClockTape
