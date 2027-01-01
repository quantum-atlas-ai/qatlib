/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Binary
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.OneMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating the final mixer from a path of any positive depth

The two factors touching the middle spin reproduce exactly the
one-layer weight. Changing that spin leaves every other factor fixed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Message Message.OneLayer

namespace Terminal

variable {p : ℕ}

/-- Add a final mixer to the given prefix. -/
def append (β : Fin p → ℝ) (θ : ℝ) : Fin (p+1) → ℝ := Fin.snoc β θ

/-- Assign a specified computational bit to the middle position. -/
def assign (a : Bits p) (z : Bool) := Function.update a (middle p) z

/-- Away from the measured position, the path is unchanged. -/
theorem off (a : Bits p) (z : Bool) {i : Pos p} (hi : i ≠ middle p) :
    assign a z i = a i := Function.update_of_ne hi _ _

/-- The new bit at the measured position. -/
theorem on (a : Bits p) (z : Bool) : assign a z (middle p) = z := Function.update_self _ _ _

private def toggle (p : ℕ) : Equiv.Perm (Bits p) :=
  Function.Involutive.toPerm (fun a : Bits p => assign a (!(a (middle p)))) (by
    intro a
    funext i
    by_cases hi : i = middle p
    · subst i
      simp only [on,Bool.not_not]
    · simp only [off _ _ hi])

/-- Averaging over the central bit counts each complete path twice. -/
theorem assign_sum (g : Bits p → ℂ) :
    ∑ a, ∑ z, g (assign a z) = 2 * ∑ a, g a := by
  have h (a : Bits p) : ∑ z, g (assign a z) = g a + g (toggle p a) := by
    have ha : assign a (a (middle p)) = a := Function.update_eq_self _ _
    change _ = g a + g (assign a (!(a (middle p))))
    rw [Fintype.sum_bool]
    cases he : a (middle p) <;> rw [he] at ha <;> simp only [ha,Bool.not_true,Bool.not_false,add_comm]
  simp only [h,Finset.sum_add_distrib,Equiv.sum_comp (toggle p) g,two_mul]

/-- The two neighbors of the measured spin. -/
def ends (a : Bits (p+1)) : Ends := (a (left (Fin.last p)),a (right (Fin.last p)))

/-- All mixer factors outside the last pair. -/
def outside (β : Fin p → ℝ) (a : Bits (p+1)) : ℂ :=
  ∏ i : Fin p, pair (append β 0) a i.castSucc

private theorem earlier (β : Fin p → ℝ) (θ : ℝ) (a : Bits (p+1)) (z : Bool) (i : Fin p) :
    pair (append β θ) (assign a z) i.castSucc = pair (append β 0) a i.castSucc := by
  have h₁ : left i.castSucc ≠ middle (p+1) := by simp [Fin.ext_iff,left,middle];omega
  have h₂ : right i.castSucc ≠ middle (p+1) := by simp [Fin.ext_iff,right,middle];omega
  have h₃ : innerLeft i.castSucc ≠ middle (p+1) := by simp [Fin.ext_iff,innerLeft,middle];omega
  have h₄ : innerRight i.castSucc ≠ middle (p+1) := by simp [Fin.ext_iff,innerRight,middle];omega
  simp only [pair,append,Fin.snoc_castSucc,off _ _ h₁,off _ _ h₂,off _ _ h₃,off _ _ h₄]

/-- Splitting the measured path into its prefix and a three-bit path. -/
theorem split (β : Fin p → ℝ) (θ : ℝ) (a : Bits (p+1)) (z : Bool) :
    f (append β θ) (assign a z) = outside β a * f (angle θ) (path (ends a) z) := by
  have h₁ : left (Fin.last p) ≠ middle (p+1) := by simp [Fin.ext_iff,left,middle]
  have h₂ : right (Fin.last p) ≠ middle (p+1) := by simp [Fin.ext_iff,right,middle];omega
  have h₃ : innerLeft (Fin.last p) = middle (p+1) := rfl
  have h₄ : innerRight (Fin.last p) = middle (p+1) := by simp [Fin.ext_iff,innerRight,middle];omega
  rw [paired,Fin.prod_univ_castSucc,path_weight,outside]
  simp only [earlier]
  rw [pair,show append β θ (Fin.last p) = θ from Fin.snoc_last _ _,h₃,h₄,
    on,off _ _ h₁,off _ _ h₂]
  unfold ends
  ring

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
