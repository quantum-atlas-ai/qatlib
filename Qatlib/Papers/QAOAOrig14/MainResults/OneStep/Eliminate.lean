/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Average
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conditional products of single-wire factors

The factors may depend on any of the retained wires. Sum out each
spectator separately, retaining the same endpoints in every factor.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep


/-- A product of conditionally separated factors can be replaced by
the product of their conditional averages. The only independence used
is invariance under flips of the other eliminated wires. -/
theorem eliminate (s : Finset V) (f : (V → Bool) → ℂ)
    (g k : V → (V → Bool) → ℂ)
    (hf : ∀ i ∈ s, ∀ x, f (toggle i x) = f x)
    (hg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, g j (toggle i x) = g j x)
    (hk : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, k j (toggle i x) = k j x)
    (h : ∀ i ∈ s, ∀ x, g i x + g i (toggle i x) = 2 * k i x) :
    avg (fun x => f x * ∏ i ∈ s, g i x) = avg (fun x => f x * ∏ i ∈ s, k i x) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    have hm : i ∈ insert i s := Finset.mem_insert_self _ _
    have hs : s ⊆ insert i s := Finset.subset_insert _ _
    have ht : ∀ j ∈ s, j ≠ i := fun j hj he => hi (he ▸ hj)
    simp only [Finset.prod_insert hi,← mul_assoc]
    refine Eq.trans ?_ (ih (fun x => f x * k i x) ?_ ?_ ?_ ?_)
    · apply by_toggle i
      intro x
      have he : ∏ j ∈ s, g j (toggle i x) = ∏ j ∈ s, g j x :=
        Finset.prod_congr rfl fun j hj => hg i hm j (hs hj) (ht j hj).symm x
      rw [hf i hm x,he,← add_mul,← mul_add,h i hm x]
      ring
    · intro j hj x
      rw [hf j (hs hj) x,hk j (hs hj) i hm (ht j hj) x]
    · exact fun j hj l hl => hg j (hs hj) l (hs hl)
    · exact fun j hj l hl => hk j (hs hj) l (hs hl)
    · exact fun j hj => h j (hs hj)

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
