/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Definitions.MessageObjects
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Coordinates on the two sides of the QAOA path

Index each pair along the forward half of Eq. (A.1). The two
positions carry opposite angles and are exchanged by reversal.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


/-- Coordinate in the path including the middle position. -/
abbrev Pos (p : ℕ) := Fin (2*p+1)

/-- Positive-coordinate position, numbered from zero here. -/
def left (r : Fin p) : Pos p := ⟨r.val,by omega⟩

/-- Corresponding negative-coordinate position. -/
def right (r : Fin p) : Pos p := ⟨2*p-r.val,by omega⟩

/-- The zero coordinate between the two halves. -/
def middle (p : ℕ) : Pos p := ⟨p,by omega⟩

/-- Every position occurs once in the paired coordinates. -/
def sites (p : ℕ) : Option (Fin p ⊕ Fin p) ≃ Pos p where
  toFun
    | none => middle p
    | some (.inl r) => left r
    | some (.inr r) => right r
  invFun i :=
    if h : i.val < p then some (.inl ⟨i.val,h⟩)
    else if h' : i.val = p then none
    else some (.inr ⟨2*p-i.val,by omega⟩)
  left_inv := by
    rintro (_ | (r|r))
    · simp [middle]
    · simp [left,r.isLt]
    · have h : p < 2*p-r.val := by omega
      simp [right,not_lt.mpr h.le,Ne.symm h.ne, Nat.sub_sub_self (show r.val ≤ 2*p by omega)]
  right_inv i := by
    by_cases h : i.val < p
    · simp [h,left]
    by_cases h' : i.val = p
    · simp [h',middle,Fin.ext_iff]
    · simp [h,h',right,Nat.sub_sub_self (show i.val ≤ 2*p by omega)]

/-- Sum over all positions, paired in the order of Eq. (A.14). -/
theorem sum_sites {M : Type} [AddCommMonoid M] (g : Pos p → M) :
    ∑ i, g i = g (middle p) + ∑ r, (g (left r) + g (right r)) := by
  rw [← (sites p).sum_comp g, Fintype.sum_option,Fintype.sum_sum_type,Finset.sum_add_distrib]
  rfl

theorem reverse_left (a : Bits p) (r : Fin p) : rev a (left r) = a (right r) := rfl

theorem reverse_right (a : Bits p) (r : Fin p) : rev a (right r) = a (left r) := by
  apply congrArg a
  exact Fin.ext (by simp [left,right];omega)

theorem reverse_middle (a : Bits p) : rev a (middle p) = a (middle p) := by
  apply congrArg a
  exact Fin.ext (by simp [middle];omega)

theorem reverse_twice (a : Bits p) : rev (rev a) = a := by
  funext i
  apply congrArg a
  exact Fin.ext (by simp;omega)

/-- Reversal permutes all bit strings, including at depth zero. -/
def reverseEquiv (p : ℕ) : Bits p ≃ Bits p := ⟨rev,rev,reverse_twice,reverse_twice⟩

theorem angles (γ : Fin p → ℝ) (r : Fin p) :
    Gamma γ (left r) = γ r ∧ Gamma γ (right r) = -γ r := by
  have h : p < 2*p-r.val := by omega
  simp [Gamma,left,right,r.isLt,not_lt.mpr h.le,Ne.symm h.ne,
    Nat.sub_sub_self (show r.val ≤ 2*p by omega)]

theorem center_angle (γ : Fin p → ℝ) : Gamma γ (middle p) = 0 := by
  simp [Gamma,middle]

/-- The exact size of the full path table. -/
theorem count (p : ℕ) : Fintype.card (Bits p) = 2 * 4^p := by
  rw [show Fintype.card (Bits p) = 2^(2*p+1) by simp [Bits],pow_succ,pow_mul,mul_comm]
  rfl

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
