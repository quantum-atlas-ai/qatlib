/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Position

@[expose] public section

/-!
# Reading an unordered list of occupied positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

/-- A legal list has no collisions and supplies only nonblank letters. -/
def Valid (z : X) (p : Fin k → Fin r × X) :=
  Function.Injective (fun j => (p j).1) ∧ ∀ j, (p j).2 ≠ z

/-- Inspect one position of an unordered list. -/
def payload (z : X) (p : Fin k → Fin r × X) (i : Fin r) : X :=
  if h : ∃ j, (p j).1 = i then (p h.choose).2 else z

omit [DecidableEq X] in
theorem Valid.read (hv : Valid z p) (j : Fin k) :
    payload z p (p j).1 = (p j).2 := by
  have h : ∃ l, (p l).1 = (p j).1 := ⟨j,rfl⟩
  rw [payload,dite_eq_left h,show h.choose = j from hv.1 h.choose_spec]

omit [DecidableEq X] in
theorem Valid.occurs (hv : Valid z p) (i : Fin r) :
    payload z p i ≠ z ↔ ∃ j, (p j).1 = i := by
  constructor
  · intro hi
    by_contra he
    exact hi (dite_eq_right he)
  · rintro ⟨j,rfl⟩
    rw [hv.read]
    exact hv.2 j

theorem Valid.count (hv : Valid z p) :
    Truncation.count z (payload z p) = k := by
  have he : (Finset.univ.filter fun i => payload z p i ≠ z) =
      Finset.univ.image (fun j => (p j).1) := by
    ext i
    simp [hv.occurs]
  rw [count_support,he,Finset.card_image_of_injective _ hv.1,Finset.card_univ,
    Fintype.card_fin]

open scoped Classical

/-- Invalid draws have zero accepted probability and decode to the
vacant word as a total-function convention. -/
def decode (z : X) (hk : k ≤ h) (p : Fin k → Fin r × X) : Small z r h :=
  if hv : Valid z p then ⟨payload z p,hv.count.trans_le hk⟩ else vacant z r h

theorem Valid.decode_val (hv : Valid z p) (hk : k ≤ h) :
    (decode z hk p).val = payload z p := by
  rw [decode,dite_eq_left hv]

theorem Valid.card (hv : Valid z p) (hk : k ≤ h) :
    (support (decode z hk p)).card = k := by
  rw [support,←count_support,hv.decode_val,hv.count]

end Qatlib.Papers.LindbladSim16.MainResults.Draw
