/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Level
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Pair the two mixer factors with the same layer index

Write the factors of Eq. (A.6) as p pairs. At the last layer the
two inward neighbours coincide with the center of the path.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


/-- The endpoint one step closer to the middle on the positive half. -/
def innerLeft (r : Fin p) : Pos p := ⟨r.val+1,by omega⟩

/-- Corresponding endpoint on the negative half. -/
def innerRight (r : Fin p) : Pos p := ⟨2*p-1-r.val,by omega⟩

def positive (r : Fin p) : Fin (2*p) := ⟨r.val,by omega⟩
def negative (r : Fin p) : Fin (2*p) := ⟨2*p-1-r.val,by omega⟩

/-- Pair the outermost edges first and the innermost edges last. -/
def edges (p : ℕ) : (Fin p ⊕ Fin p) ≃ Fin (2*p) where
  toFun := Sum.elim positive negative
  invFun i := if h : i.val < p then .inl ⟨i.val,h⟩ else .inr ⟨2*p-1-i.val,by omega⟩
  left_inv := by
    rintro (r|r)
    · simp [positive,r.isLt]
    · have h : p ≤ 2*p-1-r.val := by omega
      simp [negative,not_lt.mpr h, Nat.sub_sub_self (show r.val ≤ 2*p-1 by omega)]
  right_inv i := by
    by_cases h : i.val < p
    · simp [h,positive]
    · simp [h,negative,Nat.sub_sub_self (show i.val ≤ 2*p-1 by omega)]

theorem prod_edges {M : Type} [CommMonoid M] (g : Fin (2*p) → M) :
    ∏ i, g i = ∏ r, (g (positive r) * g (negative r)) := by
  rw [← (edges p).prod_comp g,Fintype.prod_sum_type,Finset.prod_mul_distrib]
  rfl

theorem edge_angles (β : Fin p → ℝ) (r : Fin p) :
    edgeAngle β (positive r) = β r ∧ edgeAngle β (negative r) = -β r := by
  have h : p ≤ 2*p-1-r.val := by omega
  simp [edgeAngle,positive,negative,r.isLt,not_lt.mpr h,
    Nat.sub_sub_self (show r.val ≤ 2*p-1 by omega)]

/-- The two entries in the path product at layer r. -/
def pair (β : Fin p → ℝ) (a : Bits p) (r : Fin p) :=
  q (β r) (a (left r)) (a (innerLeft r)) *
    q (-β r) (a (innerRight r)) (a (right r))

theorem paired (β : Fin p → ℝ) (a : Bits p) :
    f β a = (1/2:ℂ) * ∏ r, pair β a r := by
  rw [f,prod_edges]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  have h : (negative r).succ = right r := Fin.ext (by simp [negative,right];omega)
  rw [(edge_angles β r).1,(edge_angles β r).2,h]
  rfl

theorem inner_reverse (a : Bits p) (r : Fin p) :
    rev a (innerLeft r) = a (innerRight r) ∧
    rev a (innerRight r) = a (innerLeft r) := by
  constructor <;> apply congrArg a <;> exact Fin.ext (by simp [innerLeft,innerRight];omega)

theorem inner_matched (a : Bits p) {r : Fin p} (h : T a ≤ r.val+1) :
    a (innerLeft r) = a (innerRight r) := by
  by_cases hr : r.val+1 < p
  · let s : Fin p := ⟨r.val+1,hr⟩
    have he : innerRight r = right s := Fin.ext (by simp [innerRight,right,s];omega)
    rw [he]
    exact matched a (r := s) h
  · exact congrArg a (Fin.ext (by simp [innerLeft,innerRight];omega))

theorem inner_prime (a : Bits p) (r : Fin p) :
    prime a (innerLeft r) =
        (if r.val+1 < T a then !(a (innerLeft r)) else a (innerLeft r)) ∧
    prime a (innerRight r) =
        (if r.val+1 < T a then !(a (innerRight r)) else a (innerRight r)) := by
  by_cases hr : r.val+1 < p
  · let s : Fin p := ⟨r.val+1,hr⟩
    have he : innerRight r = right s := Fin.ext (by simp [innerRight,right,s];omega)
    rw [he]
    exact ⟨prime_left a s,prime_right a s⟩
  · have h := depth_bound a
    have hl : innerLeft r = middle p := Fin.ext (by simp [innerLeft,middle];omega)
    have he : innerRight r = middle p := Fin.ext (by simp [innerRight,middle];omega)
    simp [hl,he,prime_middle,show ¬r.val+1 < T a by omega]

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
