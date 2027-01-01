/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.BlockScore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Splitting a line by the outer label of each cell

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A B : Type} {t : ℕ} {i j : Fin 3}

/-- Cells on a line having a specified score. -/
abbrev Scored (L : Board A) (i : Fin 3) (a : A) (d : ℕ) :=
  {x : Line L i a // score L x.val.val = d}

/-- The line decomposes into one inner line per outer cell,
retaining each cell's precise score. -/
def line_blocks (P Q : Board B) (i : Fin 3) (a : High t) (b : B) (d : ℕ) :
    Scored (expand t P Q) i (a,b) d ≃
    (Σ z : Line (outer t) i a, Scored (block P Q z.val.val) i b d) where
  toFun x := ⟨⟨⟨high x.val.val.val,x.val.val.property.1⟩,congrArg Prod.fst x.val.property⟩,
    ⟨⟨⟨low x.val.val.val,x.val.val.property.2⟩,congrArg Prod.snd x.val.property⟩,
      (block_score x.val.val).symm.trans x.property⟩⟩
  invFun x := by
    let z : Cell (expand t P Q) := ⟨combine x.1.val.val x.2.val.val.val,
      x.1.val.property,x.2.val.val.property⟩
    exact ⟨⟨z,Prod.ext x.1.property x.2.val.property⟩,(block_score z).trans x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Histograms add over the disjoint blocks. -/
theorem sum_blocks [Fintype B] (P Q : Board B) (i : Fin 3) (a : High t) (b : B) (d : ℕ) :
    hist (expand t P Q) i (a,b) d =
      ∑ z : Line (outer t) i a, hist (block P Q z.val.val) i b d := by
  unfold hist
  rw [Nat.card_congr (line_blocks P Q i a b d)]
  exact Nat.card_sigma

/-- Count the outer cells on the second layer by subtraction. -/
theorem upper_size (i : Fin 3) (a : High t) :
    Fintype.card {x : Line (outer t) i a // ¬ total x.val.val = 2*t} = a.val := by
  have h := layer_size i a
  rw [Nat.card_eq_fintype_card] at h
  rw [Fintype.card_subtype_compl,h,length,Fintype.card_fin]
  omega

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
