/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinParallel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong regularity of the Latin square graph

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {L : Board A} {i j k : Fin 3} {a b : A}

variable [Fintype A] [DecidableEq A]

/-- Exactly two points have been removed. -/
theorem interior_card {x y : Cell L} (h : x ≠ y) (e : x.val i = y.val i) :
    Fintype.card (Interior e) = Fintype.card A - 2 := by
  let u : Line L i (x.val i) := ⟨x,rfl⟩
  let v : Line L i (x.val i) := ⟨y,e.symm⟩
  have hu : u ≠ v := fun t => h (congrArg Subtype.val t)
  have count : Fintype.card {z // z = u ∨ z = v} = 2 :=
    (Fintype.card_of_subtype {u,v} (by simp)).trans (Finset.card_pair hu)
  exact (Fintype.card_subtype_compl (fun z => z = u ∨ z = v)).trans
    (by rw [length,count])

/-- Latin square graphs have parameters (n², 3(n−1), n, 6), including
when the three classes admit no simultaneous nonidentity symmetry. -/
theorem parameters (L : Board A) (hn : 2 ≤ Fintype.card A) :
    (graph L).IsSRGWith ((Fintype.card A)^2) (3*(Fintype.card A-1)) (Fintype.card A) 6 where
  card := order L
  regular := regular L
  of_adj x y h := by
    obtain ⟨i,e⟩ := h.2
    rw [← Fintype.card_congr (splitCommon h.1 e),Fintype.card_sum,
      interior_card h.1 e,two,Nat.sub_add_cancel hn]
  of_not_adj := by
    intro x y h hn
    exact (Fintype.card_congr (allCross h hn).symm).trans six

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
