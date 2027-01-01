/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Placement

@[expose] public section

/-!
# Enumerating paths below a cutoff without a full table

Store the center bit, all positive bits, and only the first t
negative bits. Every assignment gives one visited path and every
visited path has exactly one such assignment.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


variable {t : ℕ}

/-- The independent bits in a pass. -/
abbrev PathCode (p t : ℕ) := Bool × (Fin p → Bool) × (Fin t → Bool)

/-- Recover the omitted half of each matched pair. -/
def expand (c : PathCode p t) (j : Pos p) : Bool :=
  match (sites p).symm j with
  | none => c.1
  | some (.inl r) => c.2.1 r
  | some (.inr r) => if h : r.val < t then c.2.2 ⟨r.val,h⟩ else c.2.1 r

theorem expand_middle (c : PathCode p t) : expand c (middle p) = c.1 := by
  change expand c (sites p none) = _
  simp only [expand,Equiv.symm_apply_apply]

theorem expand_left (c : PathCode p t) (r : Fin p) : expand c (left r) = c.2.1 r := by
  change expand c (sites p (some (.inl r))) = _
  simp only [expand,Equiv.symm_apply_apply]

theorem expand_right (c : PathCode p t) (r : Fin p) :
    expand c (right r) = if h : r.val < t then c.2.2 ⟨r.val,h⟩ else c.2.1 r := by
  change expand c (sites p (some (.inr r))) = _
  simp only [expand,Equiv.symm_apply_apply]

theorem expand_level (c : PathCode p t) : T (expand c) ≤ t := by
  refine (level_le _ t).mpr fun r hr => ?_
  simp only [expand_left,expand_right,dite_eq_right (not_lt.mpr hr)]

/-- Encode the retained positions in their natural order. -/
def retain (h : t ≤ p) (a : Bits p) : PathCode p t :=
  (a (middle p),fun r => a (left r),fun r => a (right (Fin.castLE h r)))

theorem retain_expand (h : t ≤ p) (c : PathCode p t) : retain h (expand c) = c := by
  ext r
  · exact expand_middle c
  · exact expand_left c r
  · simp only [retain,expand_right,Fin.val_castLE,dite_eq_left r.isLt]

theorem expand_retain (h : t ≤ p) (a : Bits p) (ha : T a ≤ t) : expand (retain h a) = a := by
  funext i
  obtain ⟨(_ | (r|r)),rfl⟩ := (sites p).surjective i
  · exact expand_middle (retain h a)
  · exact expand_left (retain h a) r
  · change expand _ (right r) = a (right r)
    rw [expand_right]
    split
    · rfl
    · rename_i hr
      exact matched a (ha.trans (le_of_not_gt hr))

/-- A bijection, allowing enumeration of the rectangular code space. -/
def codes (h : t ≤ p) : PathCode p t ≃ ↥(histories p t) where
  toFun c := ⟨expand c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,expand_level c⟩⟩
  invFun a := retain h a.val
  left_inv := retain_expand h
  right_inv a := Subtype.ext (expand_retain h a.val (Finset.mem_filter.mp a.property).2)

theorem codes_sum {A : Type} [AddCommMonoid A] (h : t ≤ p) (g : Bits p → A) :
    ∑ c : PathCode p t, g (expand c) = ∑ a ∈ histories p t, g a := by
  rw [← Finset.sum_attach (histories p t)]
  exact (codes h).sum_comp (fun a => g a.val)

theorem paths (h : t ≤ p) : (histories p t).card = 2^(p+t+1) := by
  rw [← Fintype.card_coe,← Fintype.card_congr (codes h)]
  simp [PathCode,pow_add,mul_comm]

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
