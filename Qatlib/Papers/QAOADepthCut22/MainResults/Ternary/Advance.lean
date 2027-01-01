/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Root

@[expose] public section

/-!
# Reusing the previous column

The zero-difference root branch needs no traversal, since it is a
multiple of the previous column. Reversal combines the other two
branches. One scan of length t now yields column t+1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Input

variable (P : Input) (t : ℕ)

private theorem twice (L : Chain) (u : ℝ) :
    L.sum t (Four.plus (u/2)).source + L.sum t (Four.plus (u/2)).source =
    L.sum t (Four.plus u).source := by
  rw [Four.plus_twice,show 2*(u/2) = u by ring]

/-- The part of an old entry unchanged except for the new rotation
comes directly from the preceding column. -/
theorem advance_old {r : ℕ} (hr : r < t) :
    P.read (t+1) r = (P.drive.c t:ℂ) * P.read t r + unpack ((P.root t).entry r) := by
  have step := P.transport_before P.initial t boundary hr
  dsimp only at step
  rw [aligned_boundary,positive_boundary,negative_boundary,other_mark P _ hr,
    add_assoc,twice,Four.odd_scale] at step
  have h := (P.scan_exact t (P.adjust P.initial t false) (Four.plus (P.kick t))).2 r hr
  rw [h,tilt_initial,boundary_eq] at step
  rw [P.read_eq (Nat.lt_succ_of_lt hr),P.read_eq hr]
  exact step

/-- The new last entry uses the same scan's unmarked functional. -/
theorem advance_last :
    P.read (t+1) t =
      ⟨P.drive.c t,P.kick t * ((P.root t).dual.u + (P.root t).dual.d)⟩ := by
  have step := P.transport_here P.initial t boundary
  dsimp only at step
  rw [aligned_boundary,positive_boundary,negative_boundary,other_sum P _ t,
    sub_neg_eq_add,add_assoc,twice] at step
  have he : (Four.odd (P.drive.c t)).exchange = Four.even (P.drive.c t) := by
    simp [Four.odd,Four.exchange,Four.even]
  rw [he,even_sum,tilt_initial,boundary_eq] at step
  have h := (P.scan_exact t (P.adjust P.initial t false) (Four.plus (P.kick t))).1
    (Four.plus (P.kick t))
  rw [P.read_eq (Nat.lt_succ_self t),step,h]
  apply Complex.ext <;>
    simp [root,Four.apply,Four.plus,Complex.mul_re,Complex.mul_im]
  ring

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
