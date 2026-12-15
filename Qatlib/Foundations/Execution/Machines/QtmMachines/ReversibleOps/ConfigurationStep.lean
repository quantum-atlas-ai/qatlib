/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Finite.Prod

/-!
# Reversible transitions on a two-way tape

A deterministic local rule reads and overwrites one cell, changes the control state, and
moves the head left, right, or not at all. The tape is indexed by the integers with finite
nonblank support. For a total rule, global injectivity is equivalent to unique incoming
directions and injectivity on state-symbol pairs. With finite control and alphabet, these
conditions also yield a predecessor for every configuration.

See [BernsteinVazirani1997], Appendix B.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.QtmMachines.ReversibleOps

/-- A local head move on a two-way tape. -/
inductive HeadMove where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Signed change in the head position. -/
def HeadMove.offset : HeadMove → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- The head displacement determines the move. -/
theorem HeadMove.offset_injective : Function.Injective HeadMove.offset := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

/-- The new state, written symbol, and head move of a local instruction. -/
structure CellUpdate (Q A : Type*) where
  /-- The destination control state. -/
  state : Q
  /-- The new symbol at the cell under the old head. -/
  write : A
  /-- The motion of the head after the write. -/
  move : HeadMove

/-- A total deterministic rule, indexed by the current state and the scanned symbol. -/
abbrev Machine (Q A : Type*) := Q → A → CellUpdate Q A

/-- A two-way tape whose distinguished blank is zero. -/
abbrev Tape (A : Type*) [Zero A] := ℤ →₀ A

/-- The complete configuration of a deterministic one-tape machine. -/
@[ext] structure Configuration (Q A : Type*) [Zero A] where
  /-- The current control state. -/
  state : Q
  /-- The work tape. -/
  tape : Tape A
  /-- The address of the scanned cell. -/
  head : ℤ

variable {Q A : Type*}

/-- Forget the head move in the local transition. -/
def cellMap (M : Machine Q A) : Q × A → Q × A :=
  fun p => ((M p.1 p.2).state, (M p.1 p.2).write)

/-- Any two transitions entering the same state move their heads in the same direction. -/
def IncomingDirectionUnique (M : Machine Q A) : Prop :=
  ∀ p a q b, (M p a).state = (M q b).state → (M p a).move = (M q b).move

variable [Zero A]

/-- Execute the rule at the current head, changing only the scanned cell. -/
noncomputable def step (M : Machine Q A) (c : Configuration Q A) : Configuration Q A :=
  let u := M c.state (c.tape c.head)
  ⟨u.state, c.tape.update c.head u.write, c.head + u.move.offset⟩

/-- A tape that already contains the written symbol at the chosen address is the output
tape of the predecessor obtained by restoring the old symbol there. -/
private theorem step_from_update (M : Machine Q A) (T : Tape A) (i : ℤ) (q : Q) (a : A)
    (h : T i = (M q a).write) :
    step M ⟨q, T.update i a, i⟩ = ⟨(M q a).state, T, i + (M q a).move.offset⟩ := by
  have hread : T.update i a i = a := by simp [Finsupp.update_apply]
  simp [step, hread, ← h]

/-- The local conditions make the full configuration update injective. -/
theorem step_injective (M : Machine Q A) (hdir : IncomingDirectionUnique M)
    (hcell : Function.Injective (cellMap M)) : Function.Injective (step M) := by
  intro c d h
  have hs : (M c.state (c.tape c.head)).state = (M d.state (d.tape d.head)).state :=
    congrArg Configuration.state h
  have hm := hdir _ _ _ _ hs
  have hi : c.head = d.head := by
    have he := congrArg Configuration.head h
    change c.head + (M c.state (c.tape c.head)).move.offset =
      d.head + (M d.state (d.tape d.head)).move.offset at he
    rw [hm] at he
    omega
  have hw : (M c.state (c.tape c.head)).write = (M d.state (d.tape d.head)).write := by
    have he := congrArg (fun x : Configuration Q A => x.tape c.head) h
    change c.tape.update c.head (M c.state (c.tape c.head)).write c.head =
      d.tape.update d.head (M d.state (d.tape d.head)).write c.head at he
    simpa [Finsupp.update_apply, hi] using he
  have hread : (c.state, c.tape c.head) = (d.state, d.tape d.head) :=
    hcell (Prod.ext hs hw)
  apply Configuration.ext (congrArg Prod.fst hread) _ hi
  calc
    c.tape = (step M c).tape.update c.head (c.tape c.head) := by simp [step]
    _ = (step M d).tape.update d.head (d.tape d.head) := by
      rw [h, hi]
      exact congrArg ((step M d).tape.update d.head) (by simpa only [hi] using congrArg Prod.snd hread)
    _ = d.tape := by simp [step]

/-- Global injectivity forces a unique incoming movement for each reachable state. -/
theorem incomingDirectionUnique_of_step_injective (M : Machine Q A)
    (hinj : Function.Injective (step M)) : IncomingDirectionUnique M := by
  intro p a q b hs
  by_contra hmove
  let i := -(M p a).move.offset
  let j := -(M q b).move.offset
  have hij : i ≠ j := by
    intro h
    apply hmove
    apply HeadMove.offset_injective
    dsimp [i, j] at h
    omega
  let T := ((0 : Tape A).update i (M p a).write).update j (M q b).write
  have hi : T i = (M p a).write := by simp [T, Finsupp.update_apply, hij]
  have hj : T j = (M q b).write := by simp [T, Finsupp.update_apply]
  have he : step M ⟨p, T.update i a, i⟩ = step M ⟨q, T.update j b, j⟩ := by
    rw [step_from_update M T i p a hi, step_from_update M T j q b hj]
    simp [hs, i, j]
  exact hij (congrArg Configuration.head (hinj he))

/-- Global injectivity also forces injectivity on the local state-symbol pairs. -/
theorem cellMap_injective_of_step_injective (M : Machine Q A)
    (hinj : Function.Injective (step M)) : Function.Injective (cellMap M) := by
  rintro ⟨p, a⟩ ⟨q, b⟩ h
  have hs : (M p a).state = (M q b).state := congrArg Prod.fst h
  have hw : (M p a).write = (M q b).write := congrArg Prod.snd h
  have hm := incomingDirectionUnique_of_step_injective M hinj p a q b hs
  let T := (0 : Tape A).update 0 (M p a).write
  have hp : T 0 = (M p a).write := by simp [T]
  have hq := hp.trans hw
  have he : step M ⟨p, T.update 0 a, 0⟩ = step M ⟨q, T.update 0 b, 0⟩ := by
    rw [step_from_update M T 0 p a hp, step_from_update M T 0 q b hq, hs, hm]
  have hc := hinj he
  apply Prod.ext (congrArg Configuration.state hc)
  simpa [Finsupp.update_apply] using congrArg (fun c : Configuration Q A => c.tape 0) hc

/-- The configuration map is injective exactly when the two local reversibility conditions hold. -/
theorem step_injective_iff (M : Machine Q A) :
    Function.Injective (step M) ↔
      IncomingDirectionUnique M ∧ Function.Injective (cellMap M) :=
  ⟨fun h => ⟨incomingDirectionUnique_of_step_injective M h,
    cellMap_injective_of_step_injective M h⟩, fun ⟨hd, hc⟩ => step_injective M hd hc⟩

/-- With finite control and alphabet, the local reversibility conditions give a predecessor
by recovering the old head position and then inverting the state-symbol pair. -/
theorem step_bijective [Finite Q] [Finite A] (M : Machine Q A)
    (hdir : IncomingDirectionUnique M) (hcell : Function.Injective (cellMap M)) :
    Function.Bijective (step M) := by
  refine ⟨step_injective M hdir hcell, ?_⟩
  intro c
  have hsurj : Function.Surjective (cellMap M) := Finite.surjective_of_injective hcell
  obtain ⟨⟨q, a⟩, hblank⟩ := hsurj (c.state, 0)
  have hs : (M q a).state = c.state := congrArg Prod.fst hblank
  let i := c.head - (M q a).move.offset
  obtain ⟨⟨p, b⟩, hpair⟩ := hsurj (c.state, c.tape i)
  have hp : (M p b).state = c.state := congrArg Prod.fst hpair
  have hw : (M p b).write = c.tape i := congrArg Prod.snd hpair
  have hm := hdir p b q a (hp.trans hs.symm)
  refine ⟨⟨p, c.tape.update i b, i⟩, ?_⟩
  rw [step_from_update M c.tape i p b hw.symm]
  exact Configuration.ext hp rfl (by simp [i, hm])

/-- The reversible configuration permutation induced by a finite local rule. -/
noncomputable def stepEquiv [Finite Q] [Finite A] (M : Machine Q A)
    (hdir : IncomingDirectionUnique M) (hcell : Function.Injective (cellMap M)) :
    Configuration Q A ≃ Configuration Q A :=
  Equiv.ofBijective (step M) (step_bijective M hdir hcell)

end Qatlib.Foundations.QtmMachines.ReversibleOps
