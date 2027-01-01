/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Bitonic.Order
public import Qatlib.Papers.LindbladSim16.MainResults.Bitonic.Permutation

@[expose] public section

/-!
# Ordering active events by decreasing physical time
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Events

open Qatlib.Papers.LindbladSim16.MainResults

variable {I X Y : Type} {n r h k b d g : ℕ}

/-- A live flag, a physical position and an arbitrary payload. -/
abbrev Event (r : ℕ) (X : Type) := Bool × Fin r × X

/-- The active list in the original compiler is in multiplication
order, with the latest times first. Inactive slots sort to the end. -/
def key (e : Event r X) := if e.1 then r-(e.2.1.val+1) else r

/-- A filler position carries the identity payload. -/
def label (z : X) (e : Event r X) := if e.1 then e.2.2 else z

theorem key_le (x : Event r X) : key x ≤ r := by
  unfold key
  split <;> omega

theorem active (x : Event r X) : key x < r ↔ x.1 = true := by
  have h := x.2.1.isLt
  cases hx : x.1 <;> simp [key,hx]; omega

theorem compare (x y : Event r X) :
    decide (key x ≤ key y) =
      (!y.1 || (x.1 && decide (y.2.1.val ≤ x.2.1.val))) := by
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  apply Bool.eq_iff_iff.mpr
  cases ha : x.1 <;> cases hb : y.1 <;> simp [key,ha,hb] <;> omega

/-- Repeated positions matter only when both records are live. -/
def Apart (x y : Event r X) := x.1 = true → y.1 = true → x.2.1 ≠ y.2.1

theorem apart_key {x y : Event r X} (h : key x ≤ key y) :
    Apart x y ↔ key x < key y ∨ y.1 = false := by
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  cases ha : x.1 <;> cases hb : y.1 <;>
    simp [key,Apart,ha,hb,Fin.ext_iff] at h ⊢ <;> omega

/-- No pair of active inputs shares the same time. -/
def Unique (x : Fin n → Event r X) :=
  ∀ i j, (x i).1 = true → (x j).1 = true → (x i).2.1 = (x j).2.1 → i = j

theorem unique_iff (x : Fin n → Event r X) :
    Unique x ↔ (List.ofFn x).Pairwise Apart := by
  rw [List.pairwise_ofFn]
  constructor
  · intro h i j hij hi hj he
    exact hij.ne (h i j hi hj he)
  · intro h i j hi hj he
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (h hlt hi hj he).elim
    · exact heq
    · exact (h hgt hj hi he.symm).elim

theorem unique_sort (x : Fin (Bitonic.ports d) → Event r X) :
    Unique (Bitonic.sort key d x) ↔ Unique x := by
  rw [unique_iff,unique_iff]
  exact (Bitonic.sort_perm key d x).pairwise_iff fun h a b => (h b a).symm

end Qatlib.Papers.LindbladSim16.MainResults.Events
