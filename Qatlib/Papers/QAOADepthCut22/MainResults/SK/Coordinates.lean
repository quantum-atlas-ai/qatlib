/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.PathCode
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# The two coordinate systems of Section 6

The center spin and all edge products determine a unique history.
The inverse is a suffix product starting at the outer bit and ending
just before the center. Here false represents +1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


/-- The independent positive and negative edge signs of Eq. (6.4). -/
abbrev Edges (p : ℕ) := (Fin p → Bool) × (Fin p → Bool)

/-- Eq. (6.7), with the two halves both stored in order of magnitude. -/
def hat (a : Bits p) : Edges p :=
  (fun r => a (left r) ^^ a (innerLeft r),fun r => a (right r) ^^ a (innerRight r))

/-- Eq. (6.10), written as a product of signs in Boolean coordinates. -/
def suffix (u : Fin p → Bool) (i : ℕ) : Bool :=
  if h : i < p then u ⟨i,h⟩ ^^ suffix u (i+1) else false
termination_by p-i

/-- The starred word with its center chosen to be +1. -/
def path (u : Edges p) : Bits p :=
  expand (false,(fun r => suffix u.1 r.val),fun r : Fin p => suffix u.2 r.val)

theorem path_middle (u : Edges p) : path u (middle p) = false := expand_middle _

theorem path_left (u : Edges p) (r : Fin p) : path u (left r) = suffix u.1 r.val :=
  expand_left _ r

theorem path_right (u : Edges p) (r : Fin p) : path u (right r) = suffix u.2 r.val := by
  simp only [path,expand_right,dite_eq_left r.isLt]

theorem path_inner (u : Edges p) (r : Fin p) :
    path u (innerLeft r) = suffix u.1 (r.val+1) ∧
    path u (innerRight r) = suffix u.2 (r.val+1) := by
  by_cases h : r.val+1 < p
  · let s : Fin p := ⟨r.val+1,h⟩
    have hm : innerRight r = right s := Fin.ext (by simp [s,innerRight,right];omega)
    rw [hm,path_right]
    exact ⟨path_left u s,rfl⟩
  · have h₁ : innerLeft r = middle p := Fin.ext (by simp [innerLeft,middle];omega)
    have h₂ : innerRight r = middle p := Fin.ext (by simp [innerRight,middle];omega)
    have hz (v : Fin p → Bool) : suffix v (r.val+1) = false := by
      rw [suffix,dite_eq_right h]
    simp only [h₁,h₂,path_middle,hz,and_self]

private theorem cancel (u : Fin p → Bool) (r : Fin p) :
    (suffix u r.val ^^ suffix u (r.val+1)) = u r := by
  rw [suffix,dite_eq_left r.isLt]
  simp

theorem hat_path (u : Edges p) : hat (path u) = u := by
  apply Prod.ext <;> funext r <;>
    simp only [hat,path_left,path_right,(path_inner u r).1,(path_inner u r).2,cancel]

/-- Insert a prescribed center after forming the suffix products. -/
def restore (u : Edges p) (b : Bool) : Bits p := fun j => path u j ^^ b

theorem hat_neg (a : Bits p) : hat (fun j => !(a j)) = hat a := by
  ext r <;> simp [hat]

theorem restored (u : Edges p) (b : Bool) :
    (hat (restore u b),restore u b (middle p)) = (u,b) := by
  unfold restore
  cases b <;> simp [path_middle,hat_neg,hat_path]

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
