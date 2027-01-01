/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Split
public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Registers

@[expose] public section

/-!
# Reassembling a joint word from independent samples
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Conditional

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (Small vacant support support_card count_support bit count labels address)
open Qatlib.Papers.LindbladSim16.MainResults.Draw

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] [DecidableEq Y] {z : X} {u : Y}

open scoped Classical

variable {s : Sample X r h} {j : Small z r h} {d : Small u r h}

/-- An invalid pair is assigned a fixed output. It has zero acceptance
probability and will not affect the grouped law. -/
def combine (j : Small z r h) (d : Small u r h) (f : Fin r → Y) : Small (z,u) r h :=
  if hf : Fits j d then ⟨join j d f,hf.bound f⟩ else vacant (z,u) r h

theorem combine_iff (f : Fin r → Y) (a : Small (z,u) r h) :
    (Fits j d ∧ combine j d f = a) ↔
      j = address a ∧ d = extras a ∧ ∀ i, j.val i ≠ z → f i = (a.val i).2 := by
  constructor
  · rintro ⟨hf,rfl⟩
    rw [combine,dite_eq_left hf]
    exact ⟨rfl,Subtype.ext (hf.extras f).symm,fun i hi => (ite_eq_right hi).symm⟩
  · rintro ⟨rfl,rfl,hm⟩
    have hf := fits_extras a
    rw [combine,dite_eq_left hf]
    refine ⟨hf,Subtype.ext ?_⟩
    funext i
    refine Prod.ext rfl ?_
    by_cases hi : (a.val i).1 = z
    · simp [join,address,extras,extra,hi]
    · exact (ite_eq_right hi).trans (hm i hi)

/-- Retrieve the coefficient letter drawn for a jump position. -/
def mark (u : Y) (s : Sample X r h) (f : Fin h → Y) (i : Fin r) :=
  if hi : ∃ l, (used s l).1 = i then f (hi.choose.castLE (Nat.le_of_lt_succ s.1.isLt))
  else u

omit [DecidableEq X] [DecidableEq Y] in
theorem mark_at (hs : keep z s) (u : Y) (f : Fin h → Y) (l : Fin s.1) :
    mark u s f (used s l).1 = f (l.castLE (Nat.le_of_lt_succ s.1.isLt)) := by
  have hl : ∃ i, (used s i).1 = (used s l).1 := ⟨l,rfl⟩
  rw [mark,dite_eq_left hl,show hl.choose = l from hs.1 hl.choose_spec]

/-- The active marks determine every jump component exactly. -/
def Matches (s : Sample X r h) (f : Fin h → Y) (a : Small (z,u) r h) :=
  ∀ l : Fin s.1, f (l.castLE (Nat.le_of_lt_succ s.1.isLt)) = (a.val (used s l).1).2

theorem matches_iff (hs : keep z s) (f : Fin h → Y) (a : Small (z,u) r h) :
    (∀ i, (output z s).val i ≠ z → mark u s f i = (a.val i).2) ↔ Matches s f a := by
  have hv : Valid z (used s) := hs
  rw [output,hv.decode_val]
  constructor
  · intro h l
    rw [←mark_at hs u f l]
    exact h _ ((hv.occurs _).mpr ⟨l,rfl⟩)
  · intro hm i hi
    obtain ⟨l,rfl⟩ := (hv.occurs i).mp hi
    rw [mark_at hs]
    exact hm l

end Qatlib.Papers.LindbladSim16.MainResults.Conditional
