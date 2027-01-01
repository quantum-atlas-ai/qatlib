/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Locality of the intercalate count in an odd expansion

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A B : Type} {t : ℕ} {i j : Fin 3}
variable {P Q : Board B}

/-- An intercalate necessarily lies in a single block. -/
theorem same_block (x : Cell (expand t P Q)) {y : Fin 3 → High t × B}
    (hy : alternative (expand t P Q) x.val y) : high y = high x.val := by
  apply constant _ _ x.property.1
  intro i
  rw [← high_splice]
  exact (hy.2 i).1

/-- The inner triples then form an intercalate in precisely that block. -/
theorem inner_alt (x : Cell (expand t P Q)) {y : Fin 3 → High t × B}
    (hy : alternative (expand t P Q) x.val y) :
    alternative (block P Q (high x.val)) (low x.val) (low y) := by
  have he := same_block x hy
  constructor
  · exact fun i h => hy.1 i (Prod.ext (congrFun he i) h)
  · intro i
    have hi := (hy.2 i).2
    rw [high_splice,he,splice_self,low_splice] at hi
    exact hi

/-- Every inner intercalate lifts with no change to its outer labels. -/
theorem lift_alt (x : Cell (expand t P Q)) {y : Fin 3 → B}
    (hy : alternative (block P Q (high x.val)) (low x.val) y) :
    alternative (expand t P Q) x.val (combine (high x.val) y) := by
  constructor
  · exact fun i h => hy.1 i (congrArg Prod.snd h)
  · intro i
    generalize hd : combine (high x.val) y = z
    have he : high z = high x.val := by rw [← hd]; rfl
    have hl : low z = y := by rw [← hd]; rfl
    change (outer t).valid (high (splice x.val z i)) ∧
      (block P Q (high (splice x.val z i))).valid (low (splice x.val z i))
    rw [high_splice,he,splice_self,low_splice,hl]
    exact ⟨x.property.1,hy.2 i⟩

/-- Intercalate counts of cells in the expanded square are exactly
their counts in the associated inner square. -/
theorem block_score (x : Cell (expand t P Q)) :
    score (expand t P Q) x.val = score (block P Q (high x.val)) (low x.val) := by
  apply Nat.card_congr
  exact
    { toFun := fun y => ⟨low y.val,inner_alt x y.property⟩
      invFun := fun y => ⟨combine (high x.val) y.val,lift_alt x y.property⟩
      left_inv := fun y => Subtype.ext (congrArg (fun u => combine u (low y.val))
        (same_block x y.property).symm)
      right_inv := fun _ => rfl }

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
