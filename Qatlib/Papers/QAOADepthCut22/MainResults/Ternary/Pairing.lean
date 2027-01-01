/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Chain

@[expose] public section

/-!
# A paired-coordinate parametrization of the full path sum

The two bits in the terminal pair must agree because the original path
has a single middle spin. The terminal functional implements precisely
this diagonal restriction and the factor one half.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message Chain

variable {p : ℕ}

/-- The pair of spins with one common absolute index. -/
def slice (a : Bits p) (i : Fin p) : Site := (a (left i),a (right i))

/-- Append the middle bit twice to the list of pairs. -/
def word (a : Bits p) := append (slice a) (a (middle p),a (middle p))

theorem word_old (a : Bits p) (i : Fin p) :
    word a i.castSucc = slice a i :=
  append_old _ _ _

theorem word_center (a : Bits p) :
    word a (Fin.last p) = (a (middle p),a (middle p)) :=
  append_last _ _

theorem word_next (a : Bits p) (i : Fin p) :
    word a i.succ = (a (innerLeft i), a (innerRight i)) := by
  by_cases h : i.val+1 < p
  · let j : Fin p := ⟨i.val+1,h⟩
    have hs : i.succ = j.castSucc := Fin.ext rfl
    have hr : right j = innerRight i := Fin.ext (by simp [right,innerRight,j];omega)
    rw [hs,word_old,slice,hr]
    rfl
  · have hs : i.succ = Fin.last p := Fin.ext (by simp;omega)
    have hl : innerLeft i = middle p := Fin.ext (by simp [innerLeft,middle];omega)
    have hr : innerRight i = middle p := Fin.ext (by simp [innerRight,middle];omega)
    rw [hs,word_center,hl,hr]

/-- The mixer in paired coordinates is exactly the one in the paper. -/
theorem word_mix (β : Fin p → ℝ) (a : Bits p) (i : Fin p) :
    mix (β i) (word a i.castSucc) (word a i.succ) = Message.pair β a i := by
  rw [word_old,word_next]
  rfl

/-- A path consists of p unconstrained pairs and the middle bit. -/
def separate (p : ℕ) : Bits p ≃ (Fin p → Site) × Bool where
  toFun a := (slice a,a (middle p))
  invFun x i :=
    match (sites p).symm i with
    | none => x.2
    | some (.inl r) => (x.1 r).1
    | some (.inr r) => (x.1 r).2
  left_inv a := by
    funext i
    obtain ⟨(_ | (r|r)),rfl⟩ := (sites p).surjective i <;>
      simp only [Equiv.symm_apply_apply] <;> rfl
  right_inv x := by
    have hl (r : Fin p) : left r = sites p (some (.inl r)) := rfl
    have hr (r : Fin p) : right r = sites p (some (.inr r)) := rfl
    have hm : middle p = sites p none := rfl
    refine Prod.ext ?_ ?_
    · funext i
      simp only [slice,hl,hr,Equiv.symm_apply_apply,Prod.mk.eta]
    · simp only [hm,Equiv.symm_apply_apply]

/-- Restrict the terminal pair to the diagonal and average over its sign. -/
def terminal (f : Bool → ℂ) (x : Site) :=
  if x.1 = x.2 then (1/2:ℂ) * f x.1 else 0

/-- A contraction with a diagonal terminal functional can be summed
over precisely the strings in the original message. -/
theorem terminal_sum (L : Chain) (f : Bool → ℂ) :
    L.sum p (terminal f) =
      ∑ a : Bits p, L.path p (word a) * ((1/2:ℂ)*f (a (middle p))) := by
  let g (x : (Fin p → Site) × Bool) :=
    L.path p (append x.1 (x.2,x.2)) * ((1/2:ℂ)*f x.2)
  change _ = ∑ a, g (separate p a)
  rw [(separate p).sum_comp g, Fintype.sum_prod_type, Chain.sum,sum_append]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp [terminal,append_last,g]

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
