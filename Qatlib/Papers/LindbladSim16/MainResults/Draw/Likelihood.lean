/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Code
import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Grouped weight of every valid active list
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

/-- Product over the actual nonblank sites. -/
def likelihood (v : Fin r × X → ℝ) (x : Small z r h) :=
  ∏ i ∈ support x, v (i,x.val i)

variable (v : Fin r × X → ℝ) (x : Small z r h)

theorem ordered_product (e : Fin k ≃ ↥(support x)) :
    (∏ j, v (listAt x e j)) = likelihood v x := by
  have he := e.prod_comp (fun i => v (i.val,x.val i.val))
  exact he.trans (Finset.prod_attach (support x) (fun i => v (i,x.val i)))

open scoped Classical

theorem permutations :
    (Fintype.card (Fin k ≃ ↥(support x))) =
      if (support x).card = k then k.factorial else 0 := by
  split
  next he =>
    let e := ((support x).orderIsoOfFin he).toEquiv
    rw [Fintype.card_equiv e,Fintype.card_fin]
  next he =>
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun e => he (by simpa using Fintype.card_congr e.symm)⟩

variable [Fintype X]

/-- Exactly k! encodings of a k-site word, all with the same product
weight, and no encodings with any other number of active slots. -/
theorem list_sum (hk : k ≤ h) :
    (∑ p : Fin k → Fin r × X,
      if Valid z p ∧ decode z hk p = x then ∏ j, v (p j) else 0) =
      if (support x).card = k then k.factorial * likelihood v x else 0 := by
  let f := fun _ : Fin k ≃ ↥(support x) => likelihood v x
  have he := Fintype.sum_of_injective (listAt (k:=k) x) (listAt_injective x) f
    (fun p => if Valid z p ∧ decode z hk p = x then ∏ j, v (p j) else 0)
    (fun p hn => ite_eq_right (fun hv => hn (hv.1.mem_range x hk hv.2)))
    (fun e => by rw [ite_eq_left ⟨valid_list x e,decode_list x hk e⟩,ordered_product])
  rw [←he]
  simp [f,permutations]

end Qatlib.Papers.LindbladSim16.MainResults.Draw
