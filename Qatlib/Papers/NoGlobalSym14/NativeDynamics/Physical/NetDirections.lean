/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.ParamFacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Geometric Latin square graphs with an arbitrary number of directions

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Net

variable {A V : Type} {d : ℕ}

/-- The d directions of a geometric Latin square graph. Specifying
any two distinct directions parametrizes the same vertex set by A².
No extra assumptions on the resulting graph parameters are imposed. -/
structure Coordinates (A V : Type) (d : ℕ) where
  label : V → Fin d → A
  pair : ∀ i j, i ≠ j → Function.Bijective (fun x => (label x i,label x j))

variable (L : Coordinates A V d)

/-- Adjacency by common coordinate, excluding the diagonal. -/
def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ i, L.label x i = L.label y i
  symm := by
    constructor
    rintro _ _ ⟨he,i,h⟩
    exact ⟨he.symm,i,h.symm⟩
  loopless := by constructor; exact fun _ h => h.1 rfl

/-- Finite coordinate comparison decides adjacency. -/
instance graphDecidable [DecidableEq V] [DecidableEq A] : DecidableRel (graph L).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ∃ i, L.label x i = L.label y i))

include L in
/-- Counting the vertices by two distinguished directions. -/
theorem order [Fintype A] [Fintype V] (hd : 2 ≤ d) :
    Fintype.card V = (Fintype.card A)^2 := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have h : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  rw [Fintype.card_congr (Equiv.ofBijective _ (L.pair i j h)),Fintype.card_prod,pow_two]

/-- Only one direction can account for an edge. -/
theorem unique {x y : V} (h : x ≠ y) {i j : Fin d} (hi : L.label x i = L.label y i)
    (hj : L.label x j = L.label y j) : i = j := by
  by_contra he
  exact h ((L.pair i j he).1 (Prod.ext hi hj))

/-- Parametrize one line by a second label. -/
def fiber (hd : 2 ≤ d) (i : Fin d) (a : A) : {z // L.label z i = a} ≃ A := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  let j := Classical.choose (exists_ne i)
  have hj : j ≠ i := Classical.choose_spec (exists_ne i)
  let e := Equiv.ofBijective _ (L.pair i j hj.symm)
  apply Equiv.ofBijective (fun z => L.label z.val j)
  constructor
  · exact fun x y h => Subtype.ext (e.injective (Prod.ext (x.property.trans y.property.symm) h))
  · intro b
    obtain ⟨z,hz⟩ := e.surjective (a,b)
    exact ⟨⟨z,congrArg Prod.fst hz⟩,congrArg Prod.snd hz⟩

end Net

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
